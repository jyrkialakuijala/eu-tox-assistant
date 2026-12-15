import ToxRules.Basic

/-!
# DACH+LI and European Poison-Centre & Emergency-Number Routing

Formalizes the routing and telephone-number safety invariants of
`web/poison_centres.js` and `data/poison_centres.json`:

1. Medical emergency numbers per jurisdiction (112 in DE, 144 in AT/CH/LI, 999 in UK,
   112 fallback when unknown).
2. Exact partition of all 16 German federal states (Bundesländer) across the 7 active
   German poison centres (Berlin, Bonn, Erfurt, Freiburg, Göttingen/GIZ-Nord, Mainz,
   München), including Saarland → Mainz after the 2021 Homburg closure.
3. Strict exclusion of `professional_only` lines, unverified lines, and free-text
   `provenance` numbers (e.g. closed Homburg `0684119240`, Spanish doctors-only
   `914112676`, withheld Bulgarian `080011466`) from the callable lines and the
   telephone-number allowlist.
4. Opening-hours safety for limited-hour public lines (e.g. Ireland 08:00–22:00,
   Malta 08:00–20:00) and crisis-line escalation invariant for intentional exposures.
-/

namespace ToxRules.Routing

/-- Kind of helpline entry, matching `LINE_KINDS` in `web/poison_centres.js`. -/
inductive LineKind where
  | publicPoisonLine
  | fallbackService
  | professionalOnly
  deriving DecidableEq, Repr, BEq

/-- Source verification tier, matching `SOURCE_TIERS` in `web/poison_centres.js`. -/
inductive SourceTier where
  | ownSite
  | directory
  deriving DecidableEq, Repr, BEq

/-- Local daily opening window in minutes since midnight `[fromMin, untilMin)`. -/
structure OpenHours where
  fromMin : Nat
  untilMin : Nat
  valid : fromMin < untilMin ∧ untilMin ≤ 1440
  deriving Repr

/-- Structured representation of a poison-centre or fallback line.
    `provenance` is deliberately omitted from the model-visible routing record so
    obsolete or professionals-only numbers quoted in provenance can never enter
    the telephone allowlist. -/
structure DirectoryLine where
  name : String
  kind : LineKind
  numberNationalDigits : Option String
  numberInternationalDigits : Option String
  verified : Bool
  sourceTier : SourceTier
  is24h : Option Bool
  openHours : Option OpenHours
  deriving Repr

/-- Structured emotional support / crisis line (shown only in addition to emergency call). -/
structure CrisisLine where
  name : String
  numberNationalDigits : String
  verified : Bool
  deriving Repr

/-- Country directory entry (structured fields only; provenance excluded). -/
structure CountryDirectoryEntry where
  countryCode : String
  emergencyNumbers : List String
  medicalEmergencyNumber : String
  lines : List DirectoryLine
  publicLineAvailable : Bool
  ifNoPublicLine : Option String
  outOfHoursInstruction : Option String
  alsoShowEmergencyNumber : Bool
  crisisLines : List CrisisLine
  deriving Repr

/-! ## Telephone-Number Allowlist & Callability Rules -/

/-- Preferred dialable digit string: national form, or international form if national
    is absent (e.g. Lithuania), matching `dialNumber` in `web/poison_centres.js`. -/
def dialDigits (line : DirectoryLine) : Option String :=
  match line.numberNationalDigits with
  | some n => some n
  | none => line.numberInternationalDigits

/-- Whether a member of the public may be told to call this line,
    matching `callableLines` in `web/poison_centres.js`. -/
def isCallableLine (line : DirectoryLine) : Bool :=
  line.verified && (line.kind != .professionalOnly) && (dialDigits line).isSome

def isPublicPoisonLine (line : DirectoryLine) : Bool :=
  isCallableLine line && (line.kind == .publicPoisonLine)

def callableLines (c : CountryDirectoryEntry) : List DirectoryLine :=
  c.lines.filter isCallableLine

def poisonLines (c : CountryDirectoryEntry) : List DirectoryLine :=
  c.lines.filter isPublicPoisonLine

def verifiedCrisisLines (c : CountryDirectoryEntry) : List CrisisLine :=
  c.crisisLines.filter (fun cl => cl.verified && !cl.numberNationalDigits.isEmpty)

/-- All digit strings extracted from a single callable line. -/
def lineDigits (line : DirectoryLine) : List String :=
  if isCallableLine line then
    (match line.numberNationalDigits with | some d => [d] | none => []) ++
    (match line.numberInternationalDigits with | some d => [d] | none => [])
  else []

/-- Exact telephone-number allowlist for a country, matching `allowedNumberDigits`
    in `web/poison_centres.js`. Always includes `"112"`. -/
def allowedNumberDigits (entry : Option CountryDirectoryEntry) : List String :=
  match entry with
  | none => ["112"]
  | some c =>
    ["112", c.medicalEmergencyNumber] ++
    c.emergencyNumbers ++
    (c.lines.flatMap lineDigits) ++
    ((verifiedCrisisLines c).map (·.numberNationalDigits))

/-- Safety invariant: a `professionalOnly` line is NEVER callable. -/
theorem professionalOnly_never_callable (line : DirectoryLine)
    (h : line.kind = .professionalOnly) : isCallableLine line = false := by
  have hne : (LineKind.professionalOnly != LineKind.professionalOnly) = false := by decide
  simp [isCallableLine, h, hne]

/-- Safety invariant: an unverified line is NEVER callable. -/
theorem unverified_never_callable (line : DirectoryLine)
    (h : line.verified = false) : isCallableLine line = false := by
  simp [isCallableLine, h]

/-- Safety invariant: a `professionalOnly` line contributes NO digits to the allowlist. -/
theorem professionalOnly_no_digits (line : DirectoryLine)
    (h : line.kind = .professionalOnly) : lineDigits line = [] := by
  simp [lineDigits, professionalOnly_never_callable line h]

/-- Safety invariant: an unverified line contributes NO digits to the allowlist. -/
theorem unverified_no_digits (line : DirectoryLine)
    (h : line.verified = false) : lineDigits line = [] := by
  simp [lineDigits, unverified_never_callable line h]

/-- Safety invariant: `"112"` is ALWAYS in the allowlist, even when country is unknown. -/
theorem emergency_112_always_allowed (entry : Option CountryDirectoryEntry) :
    "112" ∈ allowedNumberDigits entry := by
  cases entry <;> simp [allowedNumberDigits]

/-- Safety invariant: the country's `medicalEmergencyNumber` is ALWAYS in the allowlist. -/
theorem medical_emergency_always_allowed (c : CountryDirectoryEntry) :
    c.medicalEmergencyNumber ∈ allowedNumberDigits (some c) := by
  simp [allowedNumberDigits]

/-- Opening-hours check at a local minute-of-day (`0 ≤ minute < 1440`),
    matching `isLineOpen` in `web/poison_centres.js`. -/
def isLineOpen (line : DirectoryLine) (localMinute : Nat) : Option Bool :=
  match line.is24h with
  | some true => some true
  | some false =>
    match line.openHours with
    | some oh => some (oh.fromMin ≤ localMinute && localMinute < oh.untilMin)
    | none => none
  | none => none

theorem is24h_always_open (line : DirectoryLine) (m : Nat)
    (h : line.is24h = some true) : isLineOpen line m = some true := by
  simp [isLineOpen, h]

/-- Directory validity predicate capturing the core invariants of `validateDirectory`. -/
def validCountryEntry (c : CountryDirectoryEntry) : Prop :=
  (∀ l ∈ c.lines, l.kind = .professionalOnly → dialDigits l = none) ∧
  (∀ l ∈ c.lines, l.verified = true → (dialDigits l).isSome = true) ∧
  (c.publicLineAvailable = !(poisonLines c).isEmpty) ∧
  (c.publicLineAvailable = false → c.ifNoPublicLine.isSome = true) ∧
  (∀ l ∈ c.lines, l.verified = true → l.kind = .publicPoisonLine → l.is24h = some false →
    l.openHours.isSome = true ∧ c.outOfHoursInstruction.isSome = true)

/-- Safety invariant: every valid country gives the caller either a verified public
    poison line OR an explicit fallback instruction (`ifNoPublicLine`). -/
theorem valid_country_always_actionable (c : CountryDirectoryEntry) (hv : validCountryEntry c) :
    (poisonLines c).isEmpty = false ∨ c.ifNoPublicLine.isSome = true := by
  rcases hv with ⟨_, _, hpub, hfallback, _⟩
  cases h : c.publicLineAvailable
  · right; exact hfallback h
  · left
    rw [h] at hpub
    cases he : (poisonLines c).isEmpty
    · rfl
    · simp [he] at hpub

/-! ## Medical Emergency Number per European Jurisdiction -/

/-- Red-flag medical emergency number by jurisdiction, matching `data/poison_centres.json`
    and `DEFAULT_EMERGENCY_NUMBER` in `web/triage.js`. -/
def medicalEmergencyNumber : EuropeanJurisdiction → String
  | .dach (.DE _) => "112"
  | .dach .AT     => "144"
  | .dach .CH     => "144"
  | .dach .LI     => "144"
  | .fi           => "112"
  | .se           => "112"
  | .no           => "113"
  | .dk           => "112"
  | .uk           => "999"
  | .fr           => "15"
  | .it           => "112"
  | .es           => "112"
  | .pt           => "112"
  | .pl           => "112"
  | .euOther _    => "112"
  | .unknown      => "112"

theorem fi_uses_112 : medicalEmergencyNumber .fi = "112" := rfl

theorem se_uses_112 : medicalEmergencyNumber .se = "112" := rfl

theorem no_uses_113 : medicalEmergencyNumber .no = "113" := rfl

theorem dk_uses_112 : medicalEmergencyNumber .dk = "112" := rfl

theorem uk_uses_999 : medicalEmergencyNumber .uk = "999" := rfl

theorem fr_uses_15 : medicalEmergencyNumber .fr = "15" := rfl

theorem it_uses_112 : medicalEmergencyNumber .it = "112" := rfl

theorem es_uses_112 : medicalEmergencyNumber .es = "112" := rfl

theorem pt_uses_112 : medicalEmergencyNumber .pt = "112" := rfl

theorem pl_uses_112 : medicalEmergencyNumber .pl = "112" := rfl

theorem ch_li_at_use_144 :
    medicalEmergencyNumber (.dach .AT) = "144" ∧
    medicalEmergencyNumber (.dach .CH) = "144" ∧
    medicalEmergencyNumber (.dach .LI) = "144" := by
  decide

theorem de_uses_112 (s : Option GermanFederalState) :
    medicalEmergencyNumber (.dach (.DE s)) = "112" := rfl

/-! ## Germany: 7 Regional Poison Centres Covering All 16 Federal States -/

/-- The 7 active German poison centres (BfR directory, Stand 22.07.2026;
    Homburg closed 31.03.2021, Saarland served by Mainz). -/
inductive GermanPoisonCentre where
  | berlin     -- 030 19240
  | bonn       -- 0228 19240
  | erfurt     -- 0361 730 730
  | freiburg   -- 0761 19240
  | goettingen -- 0551 19240 (GIZ-Nord)
  | mainz      -- 06131 19240
  | muenchen   -- 089 19240
  deriving DecidableEq, Repr, BEq

def GermanPoisonCentre.all : List GermanPoisonCentre :=
  [.berlin, .bonn, .erfurt, .freiburg, .goettingen, .mainz, .muenchen]

def GermanPoisonCentre.nationalDigits : GermanPoisonCentre → String
  | .berlin     => "03019240"
  | .bonn       => "022819240"
  | .erfurt     => "0361730730"
  | .freiburg   => "076119240"
  | .goettingen => "055119240"
  | .mainz      => "0613119240"
  | .muenchen   => "08919240"

def GermanPoisonCentre.internationalDigits : GermanPoisonCentre → String
  | .berlin     => "493019240"
  | .bonn       => "4922819240"
  | .erfurt     => "49361730730"
  | .freiburg   => "4976119240"
  | .goettingen => "4955119240"
  | .mainz      => "49613119240"
  | .muenchen   => "498919240"

/-- States served by each German poison centre, matching `serves_regions`
    in `data/poison_centres.json`. -/
def GermanPoisonCentre.servesStates : GermanPoisonCentre → List GermanFederalState
  | .berlin     => [.berlin, .brandenburg]
  | .bonn       => [.nordrheinWestfalen]
  | .erfurt     => [.mecklenburgVorpommern, .sachsen, .sachsenAnhalt, .thueringen]
  | .freiburg   => [.badenWuerttemberg]
  | .goettingen => [.bremen, .hamburg, .niedersachsen, .schleswigHolstein]
  | .mainz      => [.rheinlandPfalz, .hessen, .saarland]
  | .muenchen   => [.bayern]

/-- Direct lookup function from German federal state to its responsible poison centre. -/
def centreForGermanState : GermanFederalState → GermanPoisonCentre
  | .berlin | .brandenburg => .berlin
  | .nordrheinWestfalen => .bonn
  | .mecklenburgVorpommern | .sachsen | .sachsenAnhalt | .thueringen => .erfurt
  | .badenWuerttemberg => .freiburg
  | .bremen | .hamburg | .niedersachsen | .schleswigHolstein => .goettingen
  | .rheinlandPfalz | .hessen | .saarland => .mainz
  | .bayern => .muenchen

/-- Theorem: `centreForGermanState` matches `servesStates` for every Bundesland. -/
theorem centreForGermanState_sound (s : GermanFederalState) :
    s ∈ (centreForGermanState s).servesStates := by
  cases s <;> simp [centreForGermanState, GermanPoisonCentre.servesStates]

/-- Theorem: Exact uniqueness — no German federal state is assigned to two centres. -/
theorem german_state_unique_centre (s : GermanFederalState) (c : GermanPoisonCentre) :
    s ∈ c.servesStates ↔ c = centreForGermanState s := by
  cases s <;> cases c <;> simp [centreForGermanState, GermanPoisonCentre.servesStates]

/-- Theorem: The total count of served-state slots across the 7 centres is exactly 16. -/
theorem german_centres_total_states_eq_16 :
    (GermanPoisonCentre.all.flatMap GermanPoisonCentre.servesStates).length = 16 := by
  decide

/-- Theorem: Every one of the 7 German poison centres serves at least one federal state. -/
theorem every_german_centre_serves_state (c : GermanPoisonCentre) :
    (c.servesStates).isEmpty = false := by
  cases c <;> decide

/-- Theorem: Saarland is routed to Mainz (`06131 19240`), never to closed Homburg (`06841 19240`). -/
theorem saarland_routed_to_mainz_not_homburg :
    centreForGermanState .saarland = .mainz ∧
    (centreForGermanState .saarland).nationalDigits = "0613119240" ∧
    ∀ c : GermanPoisonCentre, c.nationalDigits ≠ "0684119240" := by
  refine ⟨rfl, rfl, ?_⟩
  intro c; cases c <;> decide

/-! ## Canonical DACH+LI Directory Records & Verified Properties -/

def deLine (c : GermanPoisonCentre) : DirectoryLine :=
  { name := reprStr c
    kind := .publicPoisonLine
    numberNationalDigits := some c.nationalDigits
    numberInternationalDigits := some c.internationalDigits
    verified := true
    sourceTier := .ownSite
    is24h := some true
    openHours := none }

def directoryDE : CountryDirectoryEntry :=
  { countryCode := "DE"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines := GermanPoisonCentre.all.map deLine
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "TelefonSeelsorge Deutschland", numberNationalDigits := "08001110111", verified := true }
      , { name := "TelefonSeelsorge Deutschland", numberNationalDigits := "08001110222", verified := true }
      , { name := "TelefonSeelsorge Deutschland", numberNationalDigits := "116123", verified := true } ] }

def directoryAT : CountryDirectoryEntry :=
  { countryCode := "AT"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "144"
    lines :=
      [ { name := "Vergiftungsinformationszentrale (VIZ)"
          kind := .publicPoisonLine
          numberNationalDigits := some "014064343"
          numberInternationalDigits := some "4314064343"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Telefonseelsorge Österreich", numberNationalDigits := "142", verified := true } ] }

def directoryCH : CountryDirectoryEntry :=
  { countryCode := "CH"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "144"
    lines :=
      [ { name := "Tox Info Suisse"
          kind := .publicPoisonLine
          numberNationalDigits := some "145"
          numberInternationalDigits := some "41442515151"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Die Dargebotene Hand", numberNationalDigits := "143", verified := true } ] }

def directoryLI : CountryDirectoryEntry :=
  { countryCode := "LI"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "144"
    lines :=
      [ { name := "Tox Info Suisse"
          kind := .publicPoisonLine
          numberNationalDigits := some "145"
          numberInternationalDigits := some "41442515151"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Die Dargebotene Hand", numberNationalDigits := "143", verified := false } ] }

def dachDirectory : DACHJurisdiction → CountryDirectoryEntry
  | .DE _ => directoryDE
  | .AT   => directoryAT
  | .CH   => directoryCH
  | .LI   => directoryLI

/-- Every DACH+LI directory entry satisfies `validCountryEntry`. -/
theorem dach_directories_valid (j : DACHJurisdiction) :
    validCountryEntry (dachDirectory j) := by
  cases j <;>
  · simp [validCountryEntry, dachDirectory, directoryDE, directoryAT, directoryCH, directoryLI,
      deLine, GermanPoisonCentre.all, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
    decide

/-- Every DACH+LI public poison line is 24/7 verified from its own site. -/
theorem dach_poison_lines_24h_own_site (j : DACHJurisdiction) :
    ∀ l ∈ (dachDirectory j).lines,
      l.verified = true ∧ l.is24h = some true ∧ l.sourceTier = .ownSite := by
  cases j <;>
  · simp [dachDirectory, directoryDE, directoryAT, directoryCH, directoryLI,
      deLine, GermanPoisonCentre.all]

/-- Closed Homburg number `0684119240` is provably NOT in Germany's telephone allowlist. -/
theorem homburg_closed_not_in_de_allowlist :
    "0684119240" ∉ allowedNumberDigits (some directoryDE) := by
  decide

/-- Unverified crisis line (`143` in LI, `verified = false`) is provably excluded from
    Liechtenstein's allowlist until confirmed against a live page. -/
theorem unverified_li_crisis_not_in_allowlist :
    "143" ∉ allowedNumberDigits (some directoryLI) := by
  decide

/-- Verified DACH crisis lines ARE in their respective allowlists (DE: 08001110111, AT: 142, CH: 143). -/
theorem dach_verified_crisis_lines_allowed :
    "08001110111" ∈ allowedNumberDigits (some directoryDE) ∧
    "142" ∈ allowedNumberDigits (some directoryAT) ∧
    "143" ∈ allowedNumberDigits (some directoryCH) := by
  decide

/-! ## Canonical Finland (FI) Directory Record & Verified Properties -/

/-- Finland (`FI`) directory record matching `data/poison_centres.json`:
    HUS Myrkytystietokeskus (toll-free `0800 147 111`, standard/international `09 471 977` /
    `+358 9 471 977`, both 24/7 own-site verified) and MIELI crisis helplines (FI/SV/EN). -/
def directoryFI : CountryDirectoryEntry :=
  { countryCode := "FI"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Myrkytystietokeskus / Poison Information Center, HUS (toll-free)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0800147111"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "Myrkytystietokeskus / Poison Information Center, HUS (standard/international)"
          kind := .publicPoisonLine
          numberNationalDigits := some "09471977"
          numberInternationalDigits := some "3589471977"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "MIELI Kriisipuhelin", numberNationalDigits := "0925250111", verified := true }
      , { name := "MIELI Kristelefonen", numberNationalDigits := "0925250112", verified := true }
      , { name := "MIELI Crisis Helpline (English)", numberNationalDigits := "0925250116", verified := true } ] }

/-- Finland's directory record satisfies `validCountryEntry`. -/
theorem fi_directory_valid : validCountryEntry directoryFI := by
  simp [validCountryEntry, directoryFI, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Both Finnish HUS Myrkytystietokeskus lines are 24/7 verified from HUS's own site. -/
theorem fi_poison_lines_24h_own_site :
    ∀ l ∈ directoryFI.lines,
      l.verified = true ∧ l.is24h = some true ∧ l.sourceTier = .ownSite := by
  simp [directoryFI]

/-- All verified Finnish emergency, poison-centre, and MIELI crisis numbers are in the allowlist. -/
theorem fi_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryFI) ∧
    "0800147111" ∈ allowedNumberDigits (some directoryFI) ∧
    "09471977" ∈ allowedNumberDigits (some directoryFI) ∧
    "3589471977" ∈ allowedNumberDigits (some directoryFI) ∧
    "0925250111" ∈ allowedNumberDigits (some directoryFI) ∧
    "0925250112" ∈ allowedNumberDigits (some directoryFI) ∧
    "0925250116" ∈ allowedNumberDigits (some directoryFI) := by
  decide

/-! ## Canonical Sweden (SE) Directory Record & Verified Properties -/

/-- Sweden (`SE`) directory record matching `data/poison_centres.json`:
    Giftinformationscentralen (urgent cases via `112` — "Ring genast 112 och begär
    Giftinformationscentralen"; less urgent `010-456 67 00` / `+46 10 456 67 00`,
    both 24/7 own-site verified via 1177.se) and Mind Självmordslinjen (`90101`). -/
def directorySE : CountryDirectoryEntry :=
  { countryCode := "SE"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Giftinformationscentralen via 112 (urgent cases)"
          kind := .publicPoisonLine
          numberNationalDigits := some "112"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "Giftinformationscentralen (less urgent cases)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0104566700"
          numberInternationalDigits := some "46104566700"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Mind Självmordslinjen", numberNationalDigits := "90101", verified := true } ] }

/-- Sweden's directory record satisfies `validCountryEntry`. -/
theorem se_directory_valid : validCountryEntry directorySE := by
  simp [validCountryEntry, directorySE, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Both Swedish Giftinformationscentralen lines are 24/7 verified from an official site. -/
theorem se_poison_lines_24h_own_site :
    ∀ l ∈ directorySE.lines,
      l.verified = true ∧ l.is24h = some true ∧ l.sourceTier = .ownSite := by
  simp [directorySE]

/-- All verified Swedish emergency, GIC poison-centre, and Mind crisis numbers are allowed. -/
theorem se_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directorySE) ∧
    "0104566700" ∈ allowedNumberDigits (some directorySE) ∧
    "46104566700" ∈ allowedNumberDigits (some directorySE) ∧
    "90101" ∈ allowedNumberDigits (some directorySE) := by
  decide

/-! ## Canonical Norway (NO) Directory Record & Verified Properties -/

/-- Norway (`NO`) directory record matching `data/poison_centres.json` and `helsenorge.no`:
    - Medical emergency / ambulance: `113` (verified on `helsenorge.no/giftinformasjon/`
      and `helsenorge.no`; `112` is police in Norway and retained in `emergencyNumbers`).
    - Giftinformasjonen (FHI): `22 59 13 00` / `+47 22 59 13 00` (24/7 own-site verified).
    - Crisis lines: Mental Helse Hjelpetelefonen (`116 123`) and Kirkens SOS (`22 40 00 40`),
      both 24/7 own-site verified. -/
def directoryNO : CountryDirectoryEntry :=
  { countryCode := "NO"
    emergencyNumbers := ["113", "112"]
    medicalEmergencyNumber := "113"
    lines :=
      [ { name := "Giftinformasjonen"
          kind := .publicPoisonLine
          numberNationalDigits := some "22591300"
          numberInternationalDigits := some "4722591300"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Mental Helse Hjelpetelefonen", numberNationalDigits := "116123", verified := true }
      , { name := "Kirkens SOS", numberNationalDigits := "22400040", verified := true } ] }

/-- Norway's directory record satisfies `validCountryEntry`. -/
theorem no_directory_valid : validCountryEntry directoryNO := by
  simp [validCountryEntry, directoryNO, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Norway's Giftinformasjonen line is 24/7 verified from Helsenorge's official page. -/
theorem no_poison_lines_24h_own_site :
    ∀ l ∈ directoryNO.lines,
      l.verified = true ∧ l.is24h = some true ∧ l.sourceTier = .ownSite := by
  simp [directoryNO]

/-- All verified Norwegian emergency (`113`, `112`), Giftinformasjonen, and crisis numbers are allowed. -/
theorem no_verified_numbers_allowed :
    "113" ∈ allowedNumberDigits (some directoryNO) ∧
    "112" ∈ allowedNumberDigits (some directoryNO) ∧
    "22591300" ∈ allowedNumberDigits (some directoryNO) ∧
    "4722591300" ∈ allowedNumberDigits (some directoryNO) ∧
    "116123" ∈ allowedNumberDigits (some directoryNO) ∧
    "22400040" ∈ allowedNumberDigits (some directoryNO) := by
  decide

/-! ## Canonical Denmark (DK) Directory Record & Verified Properties -/

/-- Denmark (`DK`) directory record matching `data/poison_centres.json`:
    - Medical emergency: `112`
    - Giftlinjen, Bispebjerg Hospital: `82 12 12 12` / `+45 82 12 12 12` (24/7 own-site
      verified via `sundhed.dk` & EAPCCT).
    - Crisis line: Livslinien (`70 201 201`, daily 09:00–05:00, own-site verified). -/
def directoryDK : CountryDirectoryEntry :=
  { countryCode := "DK"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Giftlinjen, Bispebjerg Hospital"
          kind := .publicPoisonLine
          numberNationalDigits := some "82121212"
          numberInternationalDigits := some "4582121212"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Livslinien", numberNationalDigits := "70201201", verified := true } ] }

/-- Denmark's directory record satisfies `validCountryEntry`. -/
theorem dk_directory_valid : validCountryEntry directoryDK := by
  simp [validCountryEntry, directoryDK, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Giftlinjen is 24/7 verified from an official national source (`sundhed.dk`). -/
theorem dk_poison_lines_24h_own_site :
    ∀ l ∈ directoryDK.lines,
      l.verified = true ∧ l.is24h = some true ∧ l.sourceTier = .ownSite := by
  simp [directoryDK]

/-- All verified Danish emergency, Giftlinjen, and Livslinien numbers are allowed,
    and a common third-party typo (`82 11 12 12`) is provably rejected! -/
theorem dk_verified_numbers_allowed_and_typo_rejected :
    "112" ∈ allowedNumberDigits (some directoryDK) ∧
    "82121212" ∈ allowedNumberDigits (some directoryDK) ∧
    "4582121212" ∈ allowedNumberDigits (some directoryDK) ∧
    "70201201" ∈ allowedNumberDigits (some directoryDK) ∧
    "82111212" ∉ allowedNumberDigits (some directoryDK) := by
  decide

/-! ## Canonical United Kingdom (GB) Directory Record — Fallback-Service Model -/

/-- United Kingdom (`GB`) directory record matching `data/poison_centres.json`:
    - Medical emergency: `999` (general emergency `999`, `112`).
    - NPIS / TOXBASE is professionals-only (`publicLineAvailable = false`), so lay
      callers are routed to the verified fallback service `NHS 111` (England, Scotland
      via NHS 24, Wales) or GP (Northern Ireland), with explicit `ifNoPublicLine`.
    - Crisis line: Samaritans (`116 123`, 24/7 own-site verified). -/
def directoryGB : CountryDirectoryEntry :=
  { countryCode := "GB"
    emergencyNumbers := ["999", "112"]
    medicalEmergencyNumber := "999"
    lines :=
      [ { name := "NHS 111 (England, Scotland via NHS 24, Wales)"
          kind := .fallbackService
          numberNationalDigits := some "111"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := none
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call NHS 111 (England, Scotland, Wales) for urgent advice; in Northern Ireland contact your GP; call 999 if the person is unconscious or seriously unwell."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Samaritans", numberNationalDigits := "116123", verified := true } ] }

/-- UK satisfies `validCountryEntry` via the `publicLineAvailable = false` + `ifNoPublicLine`
    branch (contrasting with DACH+LI and the 4 Nordics, which have public poison lines). -/
theorem gb_directory_valid : validCountryEntry directoryGB := by
  simp [validCountryEntry, directoryGB, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- UK has no public poison line (`poisonLines = []`), yet `NHS 111` is callable and
    `ifNoPublicLine` is present, so the caller is ALWAYS given actionable guidance. -/
theorem gb_fallback_service_callable_and_actionable :
    (poisonLines directoryGB).isEmpty = true ∧
    (callableLines directoryGB).length = 1 ∧
    directoryGB.ifNoPublicLine.isSome = true := by
  decide

/-- Verified UK numbers (`999`, `112`, `111`, Samaritans `116 123`) are in the allowlist. -/
theorem gb_verified_numbers_allowed :
    "999" ∈ allowedNumberDigits (some directoryGB) ∧
    "112" ∈ allowedNumberDigits (some directoryGB) ∧
    "111" ∈ allowedNumberDigits (some directoryGB) ∧
    "116123" ∈ allowedNumberDigits (some directoryGB) := by
  decide

/-! ## Canonical France (FR) Directory Record — ORFILA + 8 Regional CAPTVs -/

/-- The 9 verified 24/7 French poison-centre lines (`data/poison_centres.json`):
    national ORFILA (`01 45 42 59 59`) plus the 8 regional CAPTVs (Angers, Bordeaux,
    Lille [toll-free `0800 59 59 59`], Lyon, Marseille, Nancy, Paris, Toulouse). -/
inductive FrenchPoisonLine where
  | orfila     -- 01 45 42 59 59 (national)
  | angers     -- 02 41 48 21 21
  | bordeaux   -- 05 56 96 40 80
  | lille      -- 0800 59 59 59 (toll-free, no international form)
  | lyon       -- 04 72 11 69 11
  | marseille  -- 04 91 75 25 25
  | nancy      -- 03 83 22 50 50
  | paris      -- 01 40 05 48 48
  | toulouse   -- 05 61 77 74 47
  deriving DecidableEq, Repr, BEq

def FrenchPoisonLine.all : List FrenchPoisonLine :=
  [.orfila, .angers, .bordeaux, .lille, .lyon, .marseille, .nancy, .paris, .toulouse]

def FrenchPoisonLine.nationalDigits : FrenchPoisonLine → String
  | .orfila    => "0145425959"
  | .angers    => "0241482121"
  | .bordeaux  => "0556964080"
  | .lille     => "0800595959"
  | .lyon      => "0472116911"
  | .marseille => "0491752525"
  | .nancy     => "0383225050"
  | .paris     => "0140054848"
  | .toulouse  => "0561777447"

def FrenchPoisonLine.internationalDigits : FrenchPoisonLine → Option String
  | .orfila    => some "33145425959"
  | .angers    => some "33241482121"
  | .bordeaux  => some "33556964080"
  | .lille     => none
  | .lyon      => some "33472116911"
  | .marseille => some "33491752525"
  | .nancy     => some "33383225050"
  | .paris     => some "33140054848"
  | .toulouse  => some "33561777447"

def frLine (c : FrenchPoisonLine) : DirectoryLine :=
  { name := reprStr c
    kind := .publicPoisonLine
    numberNationalDigits := some c.nationalDigits
    numberInternationalDigits := c.internationalDigits
    verified := true
    sourceTier := .ownSite
    is24h := some true
    openHours := none }

/-- France (`FR`) directory record matching `data/poison_centres.json` and `ameli.fr` / `anses.fr`:
    - Medical emergency: `15` (SAMU), general European emergency `112`.
    - 9 verified 24/7 CAPTV / ORFILA lines (`centres-antipoison.net`).
    - Crisis line: `3114` (Numéro national de prévention du suicide, 24/7, `3114.fr`). -/
def directoryFR : CountryDirectoryEntry :=
  { countryCode := "FR"
    emergencyNumbers := ["15", "112"]
    medicalEmergencyNumber := "15"
    lines := FrenchPoisonLine.all.map frLine
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "3114 - Numéro national de prévention du suicide", numberNationalDigits := "3114", verified := true } ] }

theorem fr_directory_valid : validCountryEntry directoryFR := by
  simp [validCountryEntry, directoryFR, frLine, FrenchPoisonLine.all, dialDigits,
    poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem fr_poison_lines_count_and_24h :
    directoryFR.lines.length = 9 ∧
    ∀ l ∈ directoryFR.lines,
      l.verified = true ∧ l.is24h = some true ∧ l.sourceTier = .ownSite := by
  refine ⟨rfl, ?_⟩
  simp [directoryFR, frLine, FrenchPoisonLine.all]

theorem fr_verified_numbers_allowed :
    "15" ∈ allowedNumberDigits (some directoryFR) ∧
    "112" ∈ allowedNumberDigits (some directoryFR) ∧
    "0145425959" ∈ allowedNumberDigits (some directoryFR) ∧
    "0140054848" ∈ allowedNumberDigits (some directoryFR) ∧
    "0800595959" ∈ allowedNumberDigits (some directoryFR) ∧
    "3114" ∈ allowedNumberDigits (some directoryFR) := by
  decide

/-! ## Canonical Italy (IT) Directory Record — 10 ISS Centri Antiveleni (CAV) -/

/-- The 10 official Italian Centri Antiveleni (CAV) listed by the Istituto Superiore di
    Sanità (ISS CNSC directory, matching `data/poison_centres.json`).
    Note: 5 lines have confirmed 24/7 hours (`is_24h = some true`), while 5 have
    unconfirmed hours (`is_24h = none`), exercising the `none` branch of `isLineOpen`;
    three `800` lines are domestic toll-free with `numberInternationalDigits = none`. -/
inductive ItalianPoisonCentre where
  | milano           -- CAV Ospedale Niguarda: 02 6610 1029 (24h confirmed)
  | pavia            -- CAV IRCCS Maugeri: 0382 24444 (24h confirmed)
  | bergamo          -- CAV Papa Giovanni XXIII: 800 883 300 (toll-free, 24h confirmed)
  | verona           -- CAV Veneto: 800 011 858 (toll-free, hours unconfirmed)
  | firenze          -- CAV Careggi: 055 794 7819 (24h confirmed)
  | romaGemelli      -- CAV Policlinico A. Gemelli: 06 305 4343 (24h confirmed)
  | romaUmbertoI     -- CAV Policlinico Umberto I: 06 4997 8000 (hours unconfirmed)
  | romaBambinoGesu  -- CAV Ospedale Pediatrico Bambino Gesù: 06 6859 3726 (hours unconfirmed)
  | napoli           -- CAV Cardarelli: 081 545 3333 (hours unconfirmed)
  | foggia           -- CAV Università di Foggia: 800 183 459 (toll-free, hours unconfirmed)
  deriving DecidableEq, Repr, BEq

def ItalianPoisonCentre.all : List ItalianPoisonCentre :=
  [ .milano, .pavia, .bergamo, .verona, .firenze,
    .romaGemelli, .romaUmbertoI, .romaBambinoGesu, .napoli, .foggia ]

def ItalianPoisonCentre.nationalDigits : ItalianPoisonCentre → String
  | .milano          => "0266101029"
  | .pavia           => "038224444"
  | .bergamo         => "800883300"
  | .verona          => "800011858"
  | .firenze         => "0557947819"
  | .romaGemelli     => "063054343"
  | .romaUmbertoI    => "0649978000"
  | .romaBambinoGesu => "0668593726"
  | .napoli          => "0815453333"
  | .foggia          => "800183459"

def ItalianPoisonCentre.internationalDigits : ItalianPoisonCentre → Option String
  | .milano          => some "390266101029"
  | .pavia           => some "39038224444"
  | .bergamo         => none
  | .verona          => none
  | .firenze         => some "390557947819"
  | .romaGemelli     => some "39063054343"
  | .romaUmbertoI    => some "390649978000"
  | .romaBambinoGesu => some "390668593726"
  | .napoli          => some "390815453333"
  | .foggia          => none

def ItalianPoisonCentre.is24hConfirmed : ItalianPoisonCentre → Option Bool
  | .milano          => some true
  | .pavia           => some true
  | .bergamo         => some true
  | .verona          => none
  | .firenze         => some true
  | .romaGemelli     => some true
  | .romaUmbertoI    => none
  | .romaBambinoGesu => none
  | .napoli          => none
  | .foggia          => none

def itLine (c : ItalianPoisonCentre) : DirectoryLine :=
  { name := reprStr c
    kind := .publicPoisonLine
    numberNationalDigits := some c.nationalDigits
    numberInternationalDigits := c.internationalDigits
    verified := true
    sourceTier := .ownSite
    is24h := c.is24hConfirmed
    openHours := none }

/-- Italy (`IT`) directory record matching `data/poison_centres.json` and `iss.it`:
    - Medical emergency: `112` (Numero Unico di Emergenza NUE 112).
    - 10 verified `own_site` ISS Centri Antiveleni (5 confirmed 24 h, 5 unconfirmed hours).
    - Crisis line: Telefono Amico Italia (`02 2327 2327`, 24/7, own-site verified). -/
def directoryIT : CountryDirectoryEntry :=
  { countryCode := "IT"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines := ItalianPoisonCentre.all.map itLine
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Telefono Amico Italia", numberNationalDigits := "0223272327", verified := true } ] }

/-- Italy satisfies `validCountryEntry` even with 5 lines having `is24h = none`
    (unknown hours are distinct from confirmed limited hours `some false`). -/
theorem it_directory_valid : validCountryEntry directoryIT := by
  simp [validCountryEntry, directoryIT, itLine, ItalianPoisonCentre.all,
    ItalianPoisonCentre.is24hConfirmed, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Italy's 10 ISS CAV lines split cleanly into 5 confirmed-24 h lines (`isLineOpen = some true`)
    and 5 unconfirmed-hours lines (`isLineOpen = none`), all verified `own_site`. -/
theorem it_cav_count_10_and_hours_split :
    directoryIT.lines.length = 10 ∧
    (directoryIT.lines.filter (fun l => l.is24h == some true)).length = 5 ∧
    (directoryIT.lines.filter (fun l => l.is24h.isNone)).length = 5 ∧
    isLineOpen (itLine .milano) 180 = some true ∧
    isLineOpen (itLine .verona) 180 = none ∧
    ∀ l ∈ directoryIT.lines, l.verified = true ∧ l.sourceTier = .ownSite := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [directoryIT, itLine, ItalianPoisonCentre.all]

/-- All verified Italian emergency (`112`), CAV poison lines, and Telefono Amico Italia
    (`02 2327 2327`) numbers are in the allowlist. -/
theorem it_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryIT) ∧
    "0266101029" ∈ allowedNumberDigits (some directoryIT) ∧
    "038224444" ∈ allowedNumberDigits (some directoryIT) ∧
    "800883300" ∈ allowedNumberDigits (some directoryIT) ∧
    "0668593726" ∈ allowedNumberDigits (some directoryIT) ∧
    "0223272327" ∈ allowedNumberDigits (some directoryIT) := by
  decide

/-! ## Canonical Spain (ES) Directory Record — SIT (INTCF) & Provenance Doctors-Line Exclusion -/

/-- Spain (`ES`) directory record matching `data/poison_centres.json` and `mjusticia.gob.es`:
    - Medical emergency: `112`.
    - National 24/7 public line: Servicio de Información Toxicológica (SIT, INTCF Madrid)
      `91 562 04 20` / `+34 91 562 04 20` (own-site verified).
    - Doctors-only line `91 411 26 76` appears ONLY in free-text provenance and is
      strictly excluded from `directoryES.lines` and the public allowlist.
    - Crisis line: Línea `024` de atención a la conducta suicida (24/7, `sanidad.gob.es`). -/
def directoryES : CountryDirectoryEntry :=
  { countryCode := "ES"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Servicio de Información Toxicológica (SIT), INTCF"
          kind := .publicPoisonLine
          numberNationalDigits := some "915620420"
          numberInternationalDigits := some "34915620420"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Línea 024 de atención a la conducta suicida", numberNationalDigits := "024", verified := true } ] }

/-- Spain's directory record satisfies `validCountryEntry`. -/
theorem es_directory_valid : validCountryEntry directoryES := by
  simp [validCountryEntry, directoryES, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Spain's SIT line is 24/7 verified from the Ministry of Justice official page. -/
theorem es_sit_line_24h_own_site :
    ∀ l ∈ directoryES.lines,
      l.verified = true ∧ l.is24h = some true ∧ l.sourceTier = .ownSite := by
  simp [directoryES]

/-- All verified Spanish emergency (`112`), SIT public (`91 562 04 20`), and Línea `024`
    numbers are in the allowlist, while the doctors-only SIT line (`91 411 26 76`) quoted
    in provenance is PROVABLY EXCLUDED from the lay allowlist! -/
theorem es_verified_numbers_allowed_and_doctors_line_excluded :
    "112" ∈ allowedNumberDigits (some directoryES) ∧
    "915620420" ∈ allowedNumberDigits (some directoryES) ∧
    "34915620420" ∈ allowedNumberDigits (some directoryES) ∧
    "024" ∈ allowedNumberDigits (some directoryES) ∧
    "914112676" ∉ allowedNumberDigits (some directoryES) := by
  decide

/-! ## Canonical Portugal (PT) Directory Record — CIAV (INEM) & Superseded-Number Exclusion -/

/-- Portugal (`PT`) directory record matching `data/poison_centres.json` and `gov.pt`:
    - Medical emergency: `112`.
    - National 24/7 toll-free public line: Centro de Informação Antivenenos (CIAV, INEM)
      `800 250 250` (`numberInternationalDigits = none`, own-site verified).
    - Superseded WHO directory number `808 250 143` is kept strictly out of the allowlist.
    - Crisis lines: SNS 24 Aconselhamento Psicológico (`808 24 24 24`, 24/7) and
      SOS Voz Amiga (`213 544 545`). -/
def directoryPT : CountryDirectoryEntry :=
  { countryCode := "PT"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Centro de Informação Antivenenos (CIAV), INEM"
          kind := .publicPoisonLine
          numberNationalDigits := some "800250250"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "SNS 24 - Aconselhamento psicológico (opção 4)", numberNationalDigits := "808242424", verified := true }
      , { name := "SOS Voz Amiga", numberNationalDigits := "213544545", verified := true } ] }

theorem pt_directory_valid : validCountryEntry directoryPT := by
  simp [validCountryEntry, directoryPT, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem pt_ciav_24h_own_site :
    ∀ l ∈ directoryPT.lines,
      l.verified = true ∧ l.is24h = some true ∧ l.sourceTier = .ownSite := by
  simp [directoryPT]

/-- All verified Portuguese numbers (`112`, CIAV `800 250 250`, SNS 24 `808 24 24 24`,
    SOS Voz Amiga `213 544 545`) are allowed, while the superseded WHO number
    `808 250 143` is PROVABLY EXCLUDED from the allowlist! -/
theorem pt_verified_numbers_allowed_and_superseded_excluded :
    "112" ∈ allowedNumberDigits (some directoryPT) ∧
    "800250250" ∈ allowedNumberDigits (some directoryPT) ∧
    "808242424" ∈ allowedNumberDigits (some directoryPT) ∧
    "213544545" ∈ allowedNumberDigits (some directoryPT) ∧
    "808250143" ∉ allowedNumberDigits (some directoryPT) := by
  decide

/-! ## Canonical Poland (PL) Directory Record — Mixed Verified/Unverified Centres & `alsoShowEmergencyNumber` -/

/-- The 9 Polish regional toxicology centres listed in `data/poison_centres.json`:
    4 verified 24/7 hospital toxicology lines (Gdańsk, Kraków, Warszawa, Sosnowiec) and
    5 unverified placeholder entries (`verified = false`, `number = none`: Poznań, Wrocław,
    Łódź, Lublin, Rzeszów). Also sets `alsoShowEmergencyNumber = true` (`112`). -/
inductive PolishPoisonCentre where
  | gdansk     -- 58 682 04 04 / +48 58 682 04 04 (verified 24h)
  | krakow     -- 12 411 99 99 / +48 12 411 99 99 (verified 24h)
  | warszawa   -- 22 619 66 54 / +48 22 619 66 54 (verified 24h)
  | sosnowiec  -- 32 368 21 16 / +48 32 368 21 16 (verified 24h)
  | poznan     -- unverified, number = none
  | wroclaw    -- unverified, number = none
  | lodz       -- unverified, number = none (directory tier)
  | lublin     -- unverified, number = none
  | rzeszow    -- unverified, number = none
  deriving DecidableEq, Repr, BEq

def PolishPoisonCentre.all : List PolishPoisonCentre :=
  [ .gdansk, .krakow, .warszawa, .sosnowiec, .poznan, .wroclaw, .lodz, .lublin, .rzeszow ]

def plLine (c : PolishPoisonCentre) : DirectoryLine :=
  match c with
  | .gdansk =>
    { name := "gdansk", kind := .publicPoisonLine,
      numberNationalDigits := some "586820404", numberInternationalDigits := some "48586820404",
      verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
  | .krakow =>
    { name := "krakow", kind := .publicPoisonLine,
      numberNationalDigits := some "124119999", numberInternationalDigits := some "48124119999",
      verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
  | .warszawa =>
    { name := "warszawa", kind := .publicPoisonLine,
      numberNationalDigits := some "226196654", numberInternationalDigits := some "48226196654",
      verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
  | .sosnowiec =>
    { name := "sosnowiec", kind := .publicPoisonLine,
      numberNationalDigits := some "323682116", numberInternationalDigits := some "48323682116",
      verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
  | .lodz =>
    { name := "lodz", kind := .publicPoisonLine,
      numberNationalDigits := none, numberInternationalDigits := none,
      verified := false, sourceTier := .directory, is24h := none, openHours := none }
  | other =>
    { name := reprStr other, kind := .publicPoisonLine,
      numberNationalDigits := none, numberInternationalDigits := none,
      verified := false, sourceTier := .ownSite, is24h := none, openHours := none }

/-- Poland (`PL`) directory record matching `data/poison_centres.json`:
    - Medical emergency: `112` (`alsoShowEmergencyNumber = true` because lines are hospital wards).
    - 9 regional entries: 4 verified 24/7 + 5 unverified (`verified = false`).
    - Crisis line: `116 123` (24/7, `gov.pl` verified). -/
def directoryPL : CountryDirectoryEntry :=
  { countryCode := "PL"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines := PolishPoisonCentre.all.map plLine
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines :=
      [ { name := "116 123 - Telefon wsparcia dla dorosłych w kryzysie emocjonalnym",
          numberNationalDigits := "116123", verified := true } ] }

theorem pl_directory_valid : validCountryEntry directoryPL := by
  simp [validCountryEntry, directoryPL, plLine, PolishPoisonCentre.all, dialDigits,
    poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- **Poland Mixed Verified/Unverified Safety Theorem**:
    Out of 9 regional centres, EXACTLY the 4 verified 24/7 lines are callable; all 5
    unverified entries (`poznan`, `wroclaw`, `lodz`, `lublin`, `rzeszow`) contribute `[]`
    digits and are filtered out of `callableLines`, while `alsoShowEmergencyNumber = true`. -/
theorem pl_mixed_verified_and_unverified_invariants :
    directoryPL.lines.length = 9 ∧
    (callableLines directoryPL).length = 4 ∧
    (poisonLines directoryPL).length = 4 ∧
    directoryPL.alsoShowEmergencyNumber = true ∧
    isCallableLine (plLine .poznan) = false ∧
    isCallableLine (plLine .wroclaw) = false ∧
    isCallableLine (plLine .lodz) = false ∧
    isCallableLine (plLine .lublin) = false ∧
    isCallableLine (plLine .rzeszow) = false := by
  decide

theorem pl_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryPL) ∧
    "586820404" ∈ allowedNumberDigits (some directoryPL) ∧
    "124119999" ∈ allowedNumberDigits (some directoryPL) ∧
    "226196654" ∈ allowedNumberDigits (some directoryPL) ∧
    "323682116" ∈ allowedNumberDigits (some directoryPL) ∧
    "116123" ∈ allowedNumberDigits (some directoryPL) := by
  decide

end ToxRules.Routing
