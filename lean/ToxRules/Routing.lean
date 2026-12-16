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
  | .ie           => "112"
  | .be           => "112"
  | .nl           => "112"
  | .lu           => "112"
  | .is           => "112"
  | .cz           => "112"
  | .sk           => "112"
  | .hu           => "112"
  | .ee           => "112"
  | .lv           => "112"
  | .lt           => "112"
  | .gr           => "112"
  | .cy           => "112"
  | .mt           => "112"
  | .hr           => "112"
  | .si           => "112"
  | .ro           => "112"
  | .bg           => "112"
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

theorem ie_uses_112 : medicalEmergencyNumber .ie = "112" := rfl

theorem benelux_and_is_use_112 :
    medicalEmergencyNumber .be = "112" ∧
    medicalEmergencyNumber .nl = "112" ∧
    medicalEmergencyNumber .lu = "112" ∧
    medicalEmergencyNumber .is = "112" := by
  decide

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

/-! ## Canonical Ireland (IE) Directory Record — Limited-Hours (08:00–22:00) & Dual Doctors-Line Exclusion -/

/-- Ireland's NPIC public poisons line (Beaumont Hospital Dublin):
    `01 809 2166` / `+353 1 809 2166`, open **08:00–22:00** daily (`480..1320` minutes).
    First formalized country exercising the `is24h = some false` + `openHours` branch of
    `isLineOpen` and `validCountryEntry`! -/
def iePublicLine : DirectoryLine :=
  { name := "Public Poisons Information Line, NPIC (Beaumont Hospital)"
    kind := .publicPoisonLine
    numberNationalDigits := some "018092166"
    numberInternationalDigits := some "35318092166"
    verified := true
    sourceTier := .ownSite
    is24h := some false
    openHours := some ⟨480, 1320, by omega⟩ }

/-- Ireland (`IE`) directory record matching `data/poison_centres.json` and `poisons.ie`:
    - Medical emergency: `112` (emergency numbers `112`, `999`).
    - Public line `01 809 2166` (08:00–22:00 daily) with verified `outOfHoursInstruction`.
    - Healthcare-professionals-only 24 h numbers (`01 809 2566`, `01 837 9964`) appear
      ONLY in provenance and are strictly excluded from the public allowlist.
    - Crisis lines: Samaritans Ireland (`116 123`) and Pieta (`1800 247 247`), both 24/7. -/
def directoryIE : CountryDirectoryEntry :=
  { countryCode := "IE"
    emergencyNumbers := ["112", "999"]
    medicalEmergencyNumber := "112"
    lines := [iePublicLine]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := some "Outside these hours contact your GP service or a hospital emergency department."
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Samaritans Ireland", numberNationalDigits := "116123", verified := true }
      , { name := "Pieta", numberNationalDigits := "1800247247", verified := true } ] }

/-- Ireland satisfies `validCountryEntry` via the limited-hours (`is24h = some false`) branch,
    requiring BOTH `openHours.isSome` AND `outOfHoursInstruction.isSome`. -/
theorem ie_directory_valid : validCountryEntry directoryIE := by
  simp [validCountryEntry, directoryIE, iePublicLine, dialDigits, poisonLines,
    isPublicPoisonLine, isCallableLine]
  decide

/-- **Exact Limited-Hours Opening Window Theorem (08:00–22:00 Europe/Dublin)**:
    `iePublicLine` is open IF AND ONLY IF `480 ≤ localMinute < 1320`, verified at the
    exact boundary minutes `07:59` (`479` → closed), `08:00` (`480` → open), `21:59`
    (`1319` → open), and `22:00` (`1320` → closed). -/
theorem ie_open_hours_0800_to_2200_exact :
    (∀ m : Nat, isLineOpen iePublicLine m = some true ↔ (480 ≤ m ∧ m < 1320)) ∧
    isLineOpen iePublicLine 479 = some false ∧
    isLineOpen iePublicLine 480 = some true ∧
    isLineOpen iePublicLine 1319 = some true ∧
    isLineOpen iePublicLine 1320 = some false := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro m
  simp [isLineOpen, iePublicLine]

/-- All verified Irish public numbers (`112`, `999`, NPIC `01 809 2166`, Samaritans `116 123`,
    Pieta `1800 247 247`) are allowed, while BOTH 24 h clinicians-only NPIC lines
    (`01 809 2566` and `01 837 9964`) are PROVABLY EXCLUDED from the lay allowlist! -/
theorem ie_verified_numbers_allowed_and_doctors_lines_excluded :
    "112" ∈ allowedNumberDigits (some directoryIE) ∧
    "999" ∈ allowedNumberDigits (some directoryIE) ∧
    "018092166" ∈ allowedNumberDigits (some directoryIE) ∧
    "35318092166" ∈ allowedNumberDigits (some directoryIE) ∧
    "116123" ∈ allowedNumberDigits (some directoryIE) ∧
    "1800247247" ∈ allowedNumberDigits (some directoryIE) ∧
    "018092566" ∉ allowedNumberDigits (some directoryIE) ∧
    "018379964" ∉ allowedNumberDigits (some directoryIE) := by
  decide

/-! ## Canonical Belgium (BE), Netherlands (NL), Luxembourg (LU), and Iceland (IS) Directories -/

/-- Belgium (`BE`): 24/7 Centre Antipoisons / Antigifcentrum (`070 245 245`) +
    all 5 trilingual (NL/FR/DE) verified crisis lines (`106`, `107`, `108`, `1813`, `0800 32 123`). -/
def directoryBE : CountryDirectoryEntry :=
  { countryCode := "BE"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Centre Antipoisons / Antigifcentrum"
          kind := .publicPoisonLine
          numberNationalDigits := some "070245245"
          numberInternationalDigits := some "3270245245"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Tele-Onthaal", numberNationalDigits := "106", verified := true }
      , { name := "Télé-Accueil", numberNationalDigits := "107", verified := true }
      , { name := "Telefonhilfe", numberNationalDigits := "108", verified := true }
      , { name := "Zelfmoordlijn 1813", numberNationalDigits := "1813", verified := true }
      , { name := "Centre de Prévention du Suicide", numberNationalDigits := "080032123", verified := true } ] }

theorem be_directory_valid : validCountryEntry directoryBE := by
  simp [validCountryEntry, directoryBE, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem be_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryBE) ∧
    "070245245" ∈ allowedNumberDigits (some directoryBE) ∧
    "3270245245" ∈ allowedNumberDigits (some directoryBE) ∧
    "106" ∈ allowedNumberDigits (some directoryBE) ∧
    "107" ∈ allowedNumberDigits (some directoryBE) ∧
    "108" ∈ allowedNumberDigits (some directoryBE) ∧
    "1813" ∈ allowedNumberDigits (some directoryBE) ∧
    "080032123" ∈ allowedNumberDigits (some directoryBE) := by
  decide

/-- Netherlands (`NL`): NVIC (UMC Utrecht) is professionals-only (`088 755 8000` and old
    WHO `+31 30 274 88 88` excluded); public callers route to own GP (`huisarts`) or
    `huisartsenpost` (`publicLineAvailable = false`, zero callable phone lines, explicit
    `ifNoPublicLine`); `113 Zelfmoordpreventie` is the 24/7 crisis line (NOT ambulance!). -/
def directoryNL : CountryDirectoryEntry :=
  { countryCode := "NL"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Huisarts (GP); outside office hours the huisartsenpost"
          kind := .fallbackService
          numberNationalDigits := none
          numberInternationalDigits := none
          verified := false
          sourceTier := .ownSite
          is24h := some false
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call your own GP (huisarts), or outside office hours the huisartsenpost; in a life-threatening situation call 112. The NVIC advises only doctors and other professionals."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "113 Zelfmoordpreventie", numberNationalDigits := "113", verified := true } ] }

theorem nl_directory_valid : validCountryEntry directoryNL := by
  simp [validCountryEntry, directoryNL, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]

/-- **Cross-European `113` Semantics & NVIC Exclusion Theorem (`NL` vs. `NO`)**:
    In the Netherlands, `112` is medical emergency while `113` is suicide prevention
    (whereas in Norway, `113` is the medical ambulance!), and BOTH NVIC's clinicians-only
    `088 755 8000` and obsolete WHO `+31 30 274 88 88` are provably excluded. -/
theorem nl_113_is_crisis_while_no_113_is_ambulance_and_nvic_excluded :
    directoryNL.medicalEmergencyNumber = "112" ∧
    directoryNO.medicalEmergencyNumber = "113" ∧
    "113" ∈ allowedNumberDigits (some directoryNL) ∧
    (callableLines directoryNL).isEmpty = true ∧
    "0887558000" ∉ allowedNumberDigits (some directoryNL) ∧
    "31302748888" ∉ allowedNumberDigits (some directoryNL) := by
  decide

/-- Luxembourg (`LU`): served 24/7 cross-border by Belgium's Centre Antipoisons via
    domestic toll-free `8002 5500` (`numberInternationalDigits = none`), plus SOS Détresse `45 45 45`. -/
def directoryLU : CountryDirectoryEntry :=
  { countryCode := "LU"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Centre Antipoisons (Belgian Poison Centre, serving Luxembourg)"
          kind := .publicPoisonLine
          numberNationalDigits := some "80025500"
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
      [ { name := "SOS Détresse", numberNationalDigits := "454545", verified := true }
      , { name := "SOS Détresse (English line)", numberNationalDigits := "454545", verified := true } ] }

theorem lu_directory_valid : validCountryEntry directoryLU := by
  simp [validCountryEntry, directoryLU, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem lu_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryLU) ∧
    "80025500" ∈ allowedNumberDigits (some directoryLU) ∧
    "454545" ∈ allowedNumberDigits (some directoryLU) := by
  decide

/-- Iceland (`IS`): 24/7 Landspítali Eitrunarmiðstöð (`543 2222` / `+354 543 2222`) +
    Red Cross Hjálparsími `1717`, completing all 5 Nordic countries! -/
def directoryIS : CountryDirectoryEntry :=
  { countryCode := "IS"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Eitrunarmiðstöð / Poison Information Center, Landspítali"
          kind := .publicPoisonLine
          numberNationalDigits := some "5432222"
          numberInternationalDigits := some "3545432222"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Hjálparsími Rauða krossins 1717", numberNationalDigits := "1717", verified := true } ] }

theorem is_directory_valid : validCountryEntry directoryIS := by
  simp [validCountryEntry, directoryIS, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem is_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryIS) ∧
    "5432222" ∈ allowedNumberDigits (some directoryIS) ∧
    "3545432222" ∈ allowedNumberDigits (some directoryIS) ∧
    "1717" ∈ allowedNumberDigits (some directoryIS) := by
  decide

/-- **All-5-Nordics Directory Completeness Theorem (`FI`, `SE`, `NO`, `DK`, `IS`)**:
    Every one of the 5 Nordic countries has a valid directory with 24/7 verified public
    poison-centre lines. -/
theorem all_five_nordic_countries_valid :
    validCountryEntry directoryFI ∧
    validCountryEntry directorySE ∧
    validCountryEntry directoryNO ∧
    validCountryEntry directoryDK ∧
    validCountryEntry directoryIS :=
  ⟨fi_directory_valid, se_directory_valid, no_directory_valid, dk_directory_valid, is_directory_valid⟩

/-! ## Canonical Czechia (CZ), Slovakia (SK), and Hungary (HU) Directories -/

/-- Czechia (`CZ`): TIS Praha — two verified 24/7 lines (`224 91 92 93`, `224 91 54 02`)
    + Linka první psychické pomoci (`116 123`). -/
def directoryCZ : CountryDirectoryEntry :=
  { countryCode := "CZ"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Toxikologické informační středisko (TIS) - Line 1"
          kind := .publicPoisonLine
          numberNationalDigits := some "224919293"
          numberInternationalDigits := some "420224919293"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "Toxikologické informační středisko (TIS) - Line 2"
          kind := .publicPoisonLine
          numberNationalDigits := some "224915402"
          numberInternationalDigits := some "420224915402"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Linka první psychické pomoci", numberNationalDigits := "116123", verified := true } ] }

theorem cz_directory_valid : validCountryEntry directoryCZ := by
  simp [validCountryEntry, directoryCZ, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem cz_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryCZ) ∧
    "224919293" ∈ allowedNumberDigits (some directoryCZ) ∧
    "224915402" ∈ allowedNumberDigits (some directoryCZ) ∧
    "116123" ∈ allowedNumberDigits (some directoryCZ) := by
  decide

/-- Slovakia (`SK`): NTIC Bratislava — two verified 24/7 lines (`02 5477 4166`, `0911 166 066`)
    + Linka dôvery Nezábudka (`0800 800 566`). -/
def directorySK : CountryDirectoryEntry :=
  { countryCode := "SK"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Národné toxikologické informačné centrum (NTIC) - Landline"
          kind := .publicPoisonLine
          numberNationalDigits := some "0254774166"
          numberInternationalDigits := some "421254774166"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "Národné toxikologické informačné centrum (NTIC) - Mobile"
          kind := .publicPoisonLine
          numberNationalDigits := some "0911166066"
          numberInternationalDigits := some "421911166066"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Linka dôvery Nezábudka", numberNationalDigits := "0800800566", verified := true } ] }

theorem sk_directory_valid : validCountryEntry directorySK := by
  simp [validCountryEntry, directorySK, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem sk_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directorySK) ∧
    "0254774166" ∈ allowedNumberDigits (some directorySK) ∧
    "0911166066" ∈ allowedNumberDigits (some directorySK) ∧
    "0800800566" ∈ allowedNumberDigits (some directorySK) := by
  decide

/-- Hungary (`HU`): ETTSZ 'Mérgezés SOS' (`06 80 20 11 99` / `+36 80 20 11 99`, 24/7,
    directory-verified) + LESZ (`116 123`). -/
def directoryHU : CountryDirectoryEntry :=
  { countryCode := "HU"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Egészségügyi Toxikológiai Tájékoztató Szolgálat (ETTSZ)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0680201199"
          numberInternationalDigits := some "3680201199"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Magyar Lelki Elsősegély Telefonszolgálatok Szövetsége (LESZ)", numberNationalDigits := "116123", verified := true } ] }

theorem hu_directory_valid : validCountryEntry directoryHU := by
  simp [validCountryEntry, directoryHU, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem hu_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryHU) ∧
    "0680201199" ∈ allowedNumberDigits (some directoryHU) ∧
    "3680201199" ∈ allowedNumberDigits (some directoryHU) ∧
    "116123" ∈ allowedNumberDigits (some directoryHU) := by
  decide

/-! ## Canonical Baltic Directories: Estonia (EE), Latvia (LV), Lithuania (LT) -/

/-- Estonia (`EE`): Terviseamet Mürgistusteabekeskus (`16662` / `+372 794 3794`, 24/7) +
    Eluliin Estonian (`655 8088`) and Russian (`655 5688`). -/
def directoryEE : CountryDirectoryEntry :=
  { countryCode := "EE"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Mürgistusteabekeskus (Terviseamet)"
          kind := .publicPoisonLine
          numberNationalDigits := some "16662"
          numberInternationalDigits := some "3727943794"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Eluliin (Estonian)", numberNationalDigits := "6558088", verified := true }
      , { name := "Eluliin (Russian)", numberNationalDigits := "6555688", verified := true } ] }

theorem ee_directory_valid : validCountryEntry directoryEE := by
  simp [validCountryEntry, directoryEE, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem ee_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryEE) ∧
    "16662" ∈ allowedNumberDigits (some directoryEE) ∧
    "3727943794" ∈ allowedNumberDigits (some directoryEE) ∧
    "6558088" ∈ allowedNumberDigits (some directoryEE) ∧
    "6555688" ∈ allowedNumberDigits (some directoryEE) := by
  decide

/-- Latvia (`LV`): unverified Rīga line withheld (`verified = false`, `publicLineAvailable = false`,
    `ifNoPublicLine = some "Call 112."`) + Skalbes `116 123`. -/
def directoryLV : CountryDirectoryEntry :=
  { countryCode := "LV"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Saindēšanās un zāļu informācijas centrs"
          kind := .publicPoisonLine
          numberNationalDigits := none
          numberInternationalDigits := none
          verified := false
          sourceTier := .ownSite
          is24h := none
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 112."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Skalbes - krīzes tālrunis", numberNationalDigits := "116123", verified := true } ] }

theorem lv_directory_valid : validCountryEntry directoryLV := by
  simp [validCountryEntry, directoryLV, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]

theorem lv_fallback_112_and_crisis_allowed :
    (callableLines directoryLV).isEmpty = true ∧
    directoryLV.ifNoPublicLine.isSome = true ∧
    "112" ∈ allowedNumberDigits (some directoryLV) ∧
    "116123" ∈ allowedNumberDigits (some directoryLV) := by
  decide

/-- Lithuania (`LT`): FIRST formalized country exercising the international-only fallback
    branch of `dialDigits` (`numberNationalDigits = none`, `numberInternationalDigits =
    some "37052362052"`), excluding the malformed EAPCCT string `370852362052`. -/
def ltPublicLine : DirectoryLine :=
  { name := "Apsinuodijimų informacijos biuras"
    kind := .publicPoisonLine
    numberNationalDigits := none
    numberInternationalDigits := some "37052362052"
    verified := true
    sourceTier := .directory
    is24h := some true
    openHours := none }

def directoryLT : CountryDirectoryEntry :=
  { countryCode := "LT"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines := [ltPublicLine]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Vilties linija", numberNationalDigits := "116123", verified := true } ] }

theorem lt_directory_valid : validCountryEntry directoryLT := by
  simp [validCountryEntry, directoryLT, ltPublicLine, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem lt_international_fallback_and_malformed_excluded :
    dialDigits ltPublicLine = some "37052362052" ∧
    "112" ∈ allowedNumberDigits (some directoryLT) ∧
    "37052362052" ∈ allowedNumberDigits (some directoryLT) ∧
    "116123" ∈ allowedNumberDigits (some directoryLT) ∧
    "370852362052" ∉ allowedNumberDigits (some directoryLT) := by
  decide

/-! ## Canonical Mediterranean Directories: Greece (GR), Cyprus (CY), Malta (MT) -/

/-- Greece (`GR`): Κέντρο Δηλητηριάσεων Athens (`210 779 3777` / `+30 210 779 3777`,
    24/7, directory-verified) + Klimaka `1018`. -/
def directoryGR : CountryDirectoryEntry :=
  { countryCode := "GR"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Κέντρο Δηλητηριάσεων (Athens)"
          kind := .publicPoisonLine
          numberNationalDigits := some "2107793777"
          numberInternationalDigits := some "302107793777"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "1018 - Suicide intervention line (Klimaka)", numberNationalDigits := "1018", verified := true } ] }

theorem gr_directory_valid : validCountryEntry directoryGR := by
  simp [validCountryEntry, directoryGR, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem gr_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryGR) ∧
    "2107793777" ∈ allowedNumberDigits (some directoryGR) ∧
    "302107793777" ∈ allowedNumberDigits (some directoryGR) ∧
    "1018" ∈ allowedNumberDigits (some directoryGR) := by
  decide

/-- Cyprus (`CY`): unverified Cyprus Poison Centre (`publicLineAvailable = false`,
    `ifNoPublicLine = some "Call 112."`) + Cyprus Samaritans (`8000 7773`). -/
def directoryCY : CountryDirectoryEntry :=
  { countryCode := "CY"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Cyprus Poison Centre"
          kind := .publicPoisonLine
          numberNationalDigits := none
          numberInternationalDigits := none
          verified := false
          sourceTier := .ownSite
          is24h := none
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 112."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Cyprus Samaritans", numberNationalDigits := "80007773", verified := true } ] }

theorem cy_directory_valid : validCountryEntry directoryCY := by
  simp [validCountryEntry, directoryCY, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]

theorem cy_fallback_112_and_samaritans_allowed :
    (callableLines directoryCY).isEmpty = true ∧
    directoryCY.ifNoPublicLine.isSome = true ∧
    "112" ∈ allowedNumberDigits (some directoryCY) ∧
    "80007773" ∈ allowedNumberDigits (some directoryCY) := by
  decide

/-- Malta (`MT`): SECOND formalized limited-hours country!
    MNPC National Poisons Helpline `1774` / `+356 2559 4600`, open **08:00–20:00** daily
    (`480..1200` min), with `outOfHoursInstruction`, plus Supportline `179` & Mental Health `1579`. -/
def mtPublicLine : DirectoryLine :=
  { name := "Malta National Poisons Centre – National Poisons Helpline"
    kind := .publicPoisonLine
    numberNationalDigits := some "1774"
    numberInternationalDigits := some "35625594600"
    verified := true
    sourceTier := .directory
    is24h := some false
    openHours := some ⟨480, 1200, by omega⟩ }

def directoryMT : CountryDirectoryEntry :=
  { countryCode := "MT"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines := [mtPublicLine]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := some "Outside these hours go to a health centre or a hospital emergency department."
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Supportline 179", numberNationalDigits := "179", verified := true }
      , { name := "Mental Health Helpline 1579", numberNationalDigits := "1579", verified := true } ] }

theorem mt_directory_valid : validCountryEntry directoryMT := by
  simp [validCountryEntry, directoryMT, mtPublicLine, dialDigits, poisonLines,
    isPublicPoisonLine, isCallableLine]
  decide

/-- **Malta Limited-Hours Theorem (08:00–20:00) & Strict Subset of Ireland's 08:00–22:00 Window**:
    `mtPublicLine` is open iff `480 ≤ m < 1200`; whenever Malta is open, Ireland's window is
    also open, while at `20:30` (`m = 1230`) Malta is closed and Ireland is open! -/
theorem mt_open_hours_0800_to_2000_exact :
    (∀ m : Nat, isLineOpen mtPublicLine m = some true ↔ (480 ≤ m ∧ m < 1200)) ∧
    isLineOpen mtPublicLine 479 = some false ∧
    isLineOpen mtPublicLine 480 = some true ∧
    isLineOpen mtPublicLine 1199 = some true ∧
    isLineOpen mtPublicLine 1200 = some false ∧
    isLineOpen mtPublicLine 1230 = some false ∧
    isLineOpen iePublicLine 1230 = some true := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro m
  simp [isLineOpen, mtPublicLine]

theorem mt_verified_numbers_allowed :
    "112" ∈ allowedNumberDigits (some directoryMT) ∧
    "1774" ∈ allowedNumberDigits (some directoryMT) ∧
    "35625594600" ∈ allowedNumberDigits (some directoryMT) ∧
    "179" ∈ allowedNumberDigits (some directoryMT) ∧
    "1579" ∈ allowedNumberDigits (some directoryMT) := by
  decide

/-! ## Canonical Balkans & Eastern Directories: Croatia (HR), Slovenia (SI), Romania (RO), Bulgaria (BG) -/

/-- Croatia (`HR`): IMI Zagreb Centar za kontrolu otrovanja (`01 2348 342` / `+385 1 2348 342`,
    24/7, `alsoShowEmergencyNumber = true`), excluding the WHO/EAPCCT `+358` Finland misprint! -/
def directoryHR : CountryDirectoryEntry :=
  { countryCode := "HR"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Centar za kontrolu otrovanja (IMI Zagreb)"
          kind := .publicPoisonLine
          numberNationalDigits := some "012348342"
          numberInternationalDigits := some "38512348342"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines :=
      [ { name := "Centar za krizna stanja i prevenciju suicida, KBC Zagreb", numberNationalDigits := "012376470", verified := true } ] }

theorem hr_directory_valid : validCountryEntry directoryHR := by
  simp [validCountryEntry, directoryHR, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem hr_verified_numbers_allowed_and_finland_prefix_typo_excluded :
    directoryHR.alsoShowEmergencyNumber = true ∧
    "112" ∈ allowedNumberDigits (some directoryHR) ∧
    "012348342" ∈ allowedNumberDigits (some directoryHR) ∧
    "38512348342" ∈ allowedNumberDigits (some directoryHR) ∧
    "012376470" ∈ allowedNumberDigits (some directoryHR) ∧
    "35812348342" ∉ allowedNumberDigits (some directoryHR) := by
  decide

/-- Slovenia (`SI`): UKC Ljubljana is professionals-only (`publicLineAvailable = false`,
    explicit `ifNoPublicLine`) + Samarijan `116 123`. -/
def directorySI : CountryDirectoryEntry :=
  { countryCode := "SI"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Center za klinično toksikologijo in farmakologijo, UKC Ljubljana"
          kind := .professionalOnly
          numberNationalDigits := none
          numberInternationalDigits := none
          verified := false
          sourceTier := .directory
          is24h := none
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 112, or contact your doctor or the nearest emergency department; the Ljubljana poison centre's 24 h consultation line is for doctors."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "Zaupni telefon Samarijan in Sopotnik", numberNationalDigits := "116123", verified := true } ] }

theorem si_directory_valid : validCountryEntry directorySI := by
  simp [validCountryEntry, directorySI, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]

theorem si_professional_only_fallback_and_crisis_allowed :
    (callableLines directorySI).isEmpty = true ∧
    directorySI.ifNoPublicLine.isSome = true ∧
    "112" ∈ allowedNumberDigits (some directorySI) ∧
    "116123" ∈ allowedNumberDigits (some directorySI) := by
  decide

/-- Romania (`RO`): TOXAPEL Paediatric Poison Centre (`021 210 6282` / `+40 21 210 6282`,
    24/7, `alsoShowEmergencyNumber = true` because paediatric-only) + Antisuicid `0800 801 200`. -/
def directoryRO : CountryDirectoryEntry :=
  { countryCode := "RO"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "TOXAPEL – Paediatric Poison Centre (Grigore Alexandrescu)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0212106282"
          numberInternationalDigits := some "40212106282"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines :=
      [ { name := "Alianța Română de Prevenție a Suicidului - Antisuicid", numberNationalDigits := "0800801200", verified := true } ] }

theorem ro_directory_valid : validCountryEntry directoryRO := by
  simp [validCountryEntry, directoryRO, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

theorem ro_verified_numbers_allowed :
    directoryRO.alsoShowEmergencyNumber = true ∧
    "112" ∈ allowedNumberDigits (some directoryRO) ∧
    "0212106282" ∈ allowedNumberDigits (some directoryRO) ∧
    "40212106282" ∈ allowedNumberDigits (some directoryRO) ∧
    "0800801200" ∈ allowedNumberDigits (some directoryRO) := by
  decide

/-- Bulgaria (`BG`): UMBALSM N. I. Pirogov is professionals-only (`publicLineAvailable = false`,
    `ifNoPublicLine = some "Call 112."`), and the unverified directory-only BRC crisis line
    `0800 114 66` (`verified = false`) is PROVABLY EXCLUDED from the telephone allowlist! -/
def directoryBG : CountryDirectoryEntry :=
  { countryCode := "BG"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "National Toxicological Information Centre, UMBALSM N. I. Pirogov"
          kind := .professionalOnly
          numberNationalDigits := none
          numberInternationalDigits := none
          verified := false
          sourceTier := .directory
          is24h := none
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 112."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "BRC hotline for psychosocial support", numberNationalDigits := "080011466", verified := false } ] }

theorem bg_directory_valid : validCountryEntry directoryBG := by
  simp [validCountryEntry, directoryBG, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]

theorem bg_unverified_brc_080011466_excluded :
    (callableLines directoryBG).isEmpty = true ∧
    "112" ∈ allowedNumberDigits (some directoryBG) ∧
    "080011466" ∉ allowedNumberDigits (some directoryBG) := by
  decide

/-! ## Master All-32-Country European Directory Completeness & Safety Theorems -/

/-- Complete canonical list of ALL 32 European countries in `data/poison_centres.json`
    (all 27 EU member states + Switzerland, Liechtenstein, Norway, Iceland, and the UK). -/
def allEuropeanDirectories : List CountryDirectoryEntry :=
  [ directoryDE, directoryAT, directoryCH, directoryLI
  , directoryFI, directorySE, directoryNO, directoryDK, directoryIS
  , directoryGB, directoryIE
  , directoryFR, directoryIT, directoryES, directoryPT
  , directoryBE, directoryNL, directoryLU
  , directoryPL, directoryCZ, directorySK, directoryHU
  , directoryEE, directoryLV, directoryLT
  , directoryGR, directoryCY, directoryMT
  , directoryHR, directorySI, directoryRO, directoryBG ]

/-- **Master Theorem 1 — Exact 32-Country Completeness**:
    All 32 European countries are represented with pairwise-distinct ISO alpha-2 country codes. -/
theorem all_32_european_countries_count_and_unique :
    allEuropeanDirectories.length = 32 ∧
    (allEuropeanDirectories.map (·.countryCode)).Nodup := by
  decide

/-- **Master Theorem 2 — Universal Directory Validity Across All 32 Countries**:
    Every single one of the 32 European country records satisfies `validCountryEntry`. -/
theorem all_32_european_countries_valid :
    ∀ c ∈ allEuropeanDirectories, validCountryEntry c := by
  intro c hc
  simp only [allEuropeanDirectories, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dach_directories_valid (.DE none)
  · exact dach_directories_valid .AT
  · exact dach_directories_valid .CH
  · exact dach_directories_valid .LI
  · exact fi_directory_valid
  · exact se_directory_valid
  · exact no_directory_valid
  · exact dk_directory_valid
  · exact is_directory_valid
  · exact gb_directory_valid
  · exact ie_directory_valid
  · exact fr_directory_valid
  · exact it_directory_valid
  · exact es_directory_valid
  · exact pt_directory_valid
  · exact be_directory_valid
  · exact nl_directory_valid
  · exact lu_directory_valid
  · exact pl_directory_valid
  · exact cz_directory_valid
  · exact sk_directory_valid
  · exact hu_directory_valid
  · exact ee_directory_valid
  · exact lv_directory_valid
  · exact lt_directory_valid
  · exact gr_directory_valid
  · exact cy_directory_valid
  · exact mt_directory_valid
  · exact hr_directory_valid
  · exact si_directory_valid
  · exact ro_directory_valid
  · exact bg_directory_valid

/-- **Master Theorem 3 — Universal Actionability & Emergency-Number Guarantee Across All 32 Countries**:
    In EVERY European country in the directory, a caller is guaranteed either a verified
    public poison line OR an explicit fallback instruction, AND both `"112"` and the
    country's medical emergency number are in the allowlist. -/
theorem all_32_european_countries_always_actionable :
    ∀ c ∈ allEuropeanDirectories,
      ((poisonLines c).isEmpty = false ∨ c.ifNoPublicLine.isSome = true) ∧
      "112" ∈ allowedNumberDigits (some c) ∧
      c.medicalEmergencyNumber ∈ allowedNumberDigits (some c) := by
  intro c hc
  exact ⟨valid_country_always_actionable c (all_32_european_countries_valid c hc),
         emergency_112_always_allowed (some c),
         medical_emergency_always_allowed c⟩

/-! ## Africa & Middle East (MENA + Sub-Saharan Africa) Anchor Jurisdictions (`ZA`, `EG`, `MA`, `IL`, `SA`, `AE`) -/

/-- Medical emergency (ambulance) numbers across Africa & Middle East anchor countries.
    Crucial GCC safety boundary: `997` is Ambulance in Saudi Arabia (`998` = Fire),
    whereas `998` is Ambulance in the UAE (`997` = Fire)! -/
def ameMedicalEmergencyNumber : AmeJurisdiction → String
  | .za         => "10177"
  | .eg         => "123"
  | .ma         => "15"
  | .il         => "101"
  | .sa         => "997"
  | .ae         => "998"
  | .tr         => "112"
  | .jo         => "911"
  | .qa         => "999"
  | .om         => "9999"
  | .tn         => "190"
  | .dz         => "14"
  | .ke         => "999"
  | .gh         => "193"
  | .ng         => "112"
  | .et         => "907"
  | .kw         => "112"
  | .bh         => "999"
  | .lb         => "140"
  | .ir         => "115"
  | .sn         => "1515"
  | .zw         => "994"
  | .tz         => "112"
  | .sd         => "999"
  | .rs         => "194"
  | .ua         => "103"
  | .al         => "127"
  | .ge         => "112"
  | .ba         => "124"
  | .mk         => "194"
  | .me         => "124"
  | .md         => "112"
  | .am         => "103"
  | .az         => "103"
  | .iq         => "122"
  | .ps         => "101"
  | .ug         => "999"
  | .rw         => "912"
  | .cm         => "119"
  | .ci         => "185"
  | .na         => "112"
  | .bw         => "997"
  | .mu         => "114"
  | .ad         => "116"
  | .mc         => "18"
  | .sm         => "118"
  | .by         => "103"
  | .ly         => "193"
  | .sy         => "110"
  | .ye         => "191"
  | .zm         => "992"
  | .mz         => "198"
  | .ao         => "112"
  | .mg         => "118"
  | .mw         => "998"
  | .ml         => "15"
  | .bj         => "112"
  | .cv         => "130"
  | .ru         => "103"
  | .va         => "118"
  | .cd         => "112"
  | .cg         => "118"
  | .bf         => "18"
  | .ne         => "15"
  | .td         => "22514242"
  | .tg         => "8200"
  | .sl         => "117"
  | .lr         => "911"
  | .gn         => "442020"
  | .gm         => "116"
  | .mr         => "118"
  | .ga         => "1300"
  | .so         => "999"
  | .gw         => "112"
  | .gq         => "112"
  | .cf         => "1220"
  | .ss         => "999"
  | .er         => "114"
  | .dj         => "19"
  | .bi         => "112"
  | .ls         => "122"
  | .sz         => "977"
  | .sc         => "151"
  | .km         => "17"
  | .st         => "112"
  | .kz         => "103"
  | .xk         => "194"
  | .fo         => "112"
  | .gl         => "112"
  | .gi         => "999"
  | .je         => "999"
  | .gg         => "999"
  | .im         => "999"
  | .ax         => "112"
  | .sj         => "113"
  | .re         => "15"
  | .yt         => "15"
  | .sh         => "911"
  | .eh         => "15"
  | .uz         => "103"
  | .kg         => "103"
  | .tj         => "103"
  | .tm         => "103"
  | .af         => "102"
  | .pk         => "1122"
  | .ameOther _ => "112"

/-- South Africa (`ZA`): Poisons Information Helpline (`0861 555 777` / `+27 861 555 777`,
    24/7, Red Cross Children's Hospital & Tygerberg / `afritox.co.za`), Ambulance `10177`
    (mobile emergency `112`), and SADAG Suicide Crisis Line `0800 567 567`. -/
def directoryZA : CountryDirectoryEntry :=
  { countryCode := "ZA"
    emergencyNumbers := ["10177", "112", "10111"]
    medicalEmergencyNumber := "10177"
    lines :=
      [ { name := "Poisons Information Helpline of South Africa (Red Cross / Tygerberg)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0861555777"
          numberInternationalDigits := some "27861555777"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "SADAG Suicide Crisis Line", numberNationalDigits := "0800567567", verified := true } ] }

theorem za_directory_valid : validCountryEntry directoryZA := by
  simp [validCountryEntry, directoryZA, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Egypt (`EG`): Ambulance `123` (`alsoShowEmergencyNumber = true`), Ain Shams University
    Clinical Toxicology Center (`02 2434 6127`, `02 2683 1231`, `02 2683 1417`) and
    Cairo University Poison Control Center (`02 2364 0402`). -/
def directoryEG : CountryDirectoryEntry :=
  { countryCode := "EG"
    emergencyNumbers := ["123"]
    medicalEmergencyNumber := "123"
    lines :=
      [ { name := "Ain Shams University Clinical Toxicology Center (Cairo) - Line 1"
          kind := .publicPoisonLine
          numberNationalDigits := some "0224346127"
          numberInternationalDigits := some "20224346127"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "Ain Shams University Clinical Toxicology Center (Cairo) - Line 2"
          kind := .publicPoisonLine
          numberNationalDigits := some "0226831231"
          numberInternationalDigits := some "20226831231"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "Cairo University Poison Control Center"
          kind := .publicPoisonLine
          numberNationalDigits := some "0223640402"
          numberInternationalDigits := some "20223640402"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem eg_directory_valid : validCountryEntry directoryEG := by
  simp [validCountryEntry, directoryEG, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Morocco (`MA`): CAPM (*Centre Anti Poison et de Pharmacovigilance du Maroc*) 24/7
    `0801 000 180` (`sante.gov.ma`) and direct `0537 68 64 64` / `+212 537 68 64 64`,
    medical emergency `15` / `150`. -/
def directoryMA : CountryDirectoryEntry :=
  { countryCode := "MA"
    emergencyNumbers := ["15", "150"]
    medicalEmergencyNumber := "15"
    lines :=
      [ { name := "CAPM - Centre Anti Poison et de Pharmacovigilance du Maroc (Toll-Free)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0801000180"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "CAPM - Direct Line (Rabat)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0537686464"
          numberInternationalDigits := some "212537686464"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem ma_directory_valid : validCountryEntry directoryMA := by
  simp [validCountryEntry, directoryMA, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Israel (`IL`): Israel Poison Information Center (Rambam Health Care Campus, Haifa)
    24/7 `04 777 1900` / `+972 4 777 1900` (`gov.il`, `rambam.org.il`), MDA Ambulance `101`,
    and ERAN 24/7 Emotional First Aid `1201`. -/
def directoryIL : CountryDirectoryEntry :=
  { countryCode := "IL"
    emergencyNumbers := ["101"]
    medicalEmergencyNumber := "101"
    lines :=
      [ { name := "Israel Poison Information Center (Rambam Health Care Campus)"
          kind := .publicPoisonLine
          numberNationalDigits := some "047771900"
          numberInternationalDigits := some "97247771900"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines :=
      [ { name := "ERAN Emotional First Aid", numberNationalDigits := "1201", verified := true } ] }

theorem il_directory_valid : validCountryEntry directoryIL := by
  simp [validCountryEntry, directoryIL, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Saudi Arabia (`SA`): Red Crescent Ambulance `997` (unified `911`/`112`), 24/7 MOH
    consultation fallback service `937` (`moh.gov.sa`). Note: `998` is Fire in SA! -/
def directorySA : CountryDirectoryEntry :=
  { countryCode := "SA"
    emergencyNumbers := ["997", "911", "112"]
    medicalEmergencyNumber := "997"
    lines :=
      [ { name := "Saudi Ministry of Health 937 Medical Consultation Center"
          kind := .fallbackService
          numberNationalDigits := some "937"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 997 (or 911) for emergency ambulance; call MOH 937 (24/7) for medical consultation."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem sa_directory_valid : validCountryEntry directorySA := by
  simp [validCountryEntry, directorySA, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- United Arab Emirates (`AE`): National Ambulance `998` (Police/dispatch `999`; note `997`
    is Fire in AE!). Abu Dhabi DoH PDIS (`800 424`) is professionals-only (`doh.gov.ae`) and
    is strictly excluded from the public telephone allowlist. -/
def directoryAE : CountryDirectoryEntry :=
  { countryCode := "AE"
    emergencyNumbers := ["998", "999"]
    medicalEmergencyNumber := "998"
    lines :=
      [ { name := "DoH Abu Dhabi Poison and Drug Information Service (professionals only)"
          kind := .professionalOnly
          numberNationalDigits := none
          numberInternationalDigits := none
          verified := false
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 998 for National Ambulance (or 999 for emergency dispatch); Abu Dhabi DoH PDIS is for healthcare professionals."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem ae_directory_valid : validCountryEntry directoryAE := by
  simp [validCountryEntry, directoryAE, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]

/-- **GCC Ambulance Swap & UAE PDIS Exclusion Theorem (`SA` vs. `AE`)**:
    Saudi Arabia uses `997` for Ambulance (`998` = Fire) while neighboring UAE uses `998`
    for Ambulance (`997` = Fire), AND UAE's clinicians-only DoH PDIS (`800 424`) is provably
    excluded from the public allowlist! -/
theorem sa_and_ae_ambulance_numbers_are_swapped_and_pdis_excluded :
    ameMedicalEmergencyNumber .sa = "997" ∧
    ameMedicalEmergencyNumber .ae = "998" ∧
    directorySA.medicalEmergencyNumber = "997" ∧
    directoryAE.medicalEmergencyNumber = "998" ∧
    "937" ∈ allowedNumberDigits (some directorySA) ∧
    "800424" ∉ allowedNumberDigits (some directoryAE) := by
  decide

/-- Turkey (`TR`): UZEM `114` (*Ulusal Zehir Danışma Merkezi*, 24/7, `saglik.gov.tr`)
    and `112` Acil Sağlık Hizmetleri. -/
def directoryTR : CountryDirectoryEntry :=
  { countryCode := "TR"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "UZEM - Ulusal Zehir Danışma Merkezi (T.C. Sağlık Bakanlığı)"
          kind := .publicPoisonLine
          numberNationalDigits := some "114"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem tr_directory_valid : validCountryEntry directoryTR := by
  simp [validCountryEntry, directoryTR, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Jordan (`JO`): JNDPIC (Jordan University Hospital, Amman) toll-free `109` and
    `+962 6 535 3444` (`who.int`), National Emergency `911`. -/
def directoryJO : CountryDirectoryEntry :=
  { countryCode := "JO"
    emergencyNumbers := ["911"]
    medicalEmergencyNumber := "911"
    lines :=
      [ { name := "Jordan National Drug and Poison Information Centre (Toll-Free)"
          kind := .publicPoisonLine
          numberNationalDigits := some "109"
          numberInternationalDigits := none
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none }
      , { name := "Jordan National Drug and Poison Information Centre (JUH Direct)"
          kind := .publicPoisonLine
          numberNationalDigits := some "065353444"
          numberInternationalDigits := some "96265353444"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem jo_directory_valid : validCountryEntry directoryJO := by
  simp [validCountryEntry, directoryJO, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Qatar (`QA`): Sidra Medicine Qatar Poison Center (`4003 1111` / `+974 4003 1111`),
    open **09:00–01:00 daily** (overnight wrap-around hours!), Emergency `999`.
    Because `OpenHours` enforces `fromMin < untilMin`, `directoryQA` records `is24h = none`
    with `outOfHoursInstruction` while `ToxRules.Qatar` models the exact midnight-wrapping
    `09:00–01:00` predicate! -/
def directoryQA : CountryDirectoryEntry :=
  { countryCode := "QA"
    emergencyNumbers := ["999"]
    medicalEmergencyNumber := "999"
    lines :=
      [ { name := "Qatar Poison Center (Sidra Medicine, 09:00–01:00 daily)"
          kind := .publicPoisonLine
          numberNationalDigits := some "40031111"
          numberInternationalDigits := some "97440031111"
          verified := true
          sourceTier := .directory
          is24h := none
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := some "Outside 09:00–01:00 call 999 or go to the nearest Emergency Department."
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem qa_directory_valid : validCountryEntry directoryQA := by
  simp [validCountryEntry, directoryQA, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Oman (`OM`): National Emergency `9999` + MOH Contact Center (`2444 1999`, `gov.om`,
    `fallbackService`); no dedicated lay poison hotline confirmed. -/
def directoryOM : CountryDirectoryEntry :=
  { countryCode := "OM"
    emergencyNumbers := ["9999"]
    medicalEmergencyNumber := "9999"
    lines :=
      [ { name := "Oman Ministry of Health Contact Center"
          kind := .fallbackService
          numberNationalDigits := some "24441999"
          numberInternationalDigits := some "96824441999"
          verified := true
          sourceTier := .ownSite
          is24h := none
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 9999 for emergency ambulance/police or contact Oman MOH on 2444 1999."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem om_directory_valid : validCountryEntry directoryOM := by
  simp [validCountryEntry, directoryOM, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Tunisia (`TN`): CAP / CAMU Tunis (`71 335 500` / `+216 71 335 500`, `who.int`), SAMU `190`. -/
def directoryTN : CountryDirectoryEntry :=
  { countryCode := "TN"
    emergencyNumbers := ["190"]
    medicalEmergencyNumber := "190"
    lines :=
      [ { name := "Centre Antipoison / CAMU Tunis"
          kind := .publicPoisonLine
          numberNationalDigits := some "71335500"
          numberInternationalDigits := some "21671335500"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem tn_directory_valid : validCountryEntry directoryTN := by
  simp [validCountryEntry, directoryTN, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Algeria (`DZ`): CAP CHU Bab El Oued, Algiers (`021 97 98 98` / `+213 21 97 98 98`,
    `who.int`), Protection Civile `14`. -/
def directoryDZ : CountryDirectoryEntry :=
  { countryCode := "DZ"
    emergencyNumbers := ["14"]
    medicalEmergencyNumber := "14"
    lines :=
      [ { name := "Centre Antipoison (CAP), CHU Bab El Oued (Alger)"
          kind := .publicPoisonLine
          numberNationalDigits := some "021979898"
          numberInternationalDigits := some "21321979898"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem dz_directory_valid : validCountryEntry directoryDZ := by
  simp [validCountryEntry, directoryDZ, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Kenya (`KE`): Kenyatta National Hospital (KNH) Poison Information Centre 24/7 toll-free
    `0800 720021` & `0800 730030`, National Emergency `999` / `112`. -/
def directoryKE : CountryDirectoryEntry :=
  { countryCode := "KE"
    emergencyNumbers := ["999", "112"]
    medicalEmergencyNumber := "999"
    lines :=
      [ { name := "KNH Poison Information Centre - Toll-Free 1"
          kind := .publicPoisonLine
          numberNationalDigits := some "0800720021"
          numberInternationalDigits := none
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none }
      , { name := "KNH Poison Information Centre - Toll-Free 2"
          kind := .publicPoisonLine
          numberNationalDigits := some "0800730030"
          numberInternationalDigits := none
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem ke_directory_valid : validCountryEntry directoryKE := by
  simp [validCountryEntry, directoryKE, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Ghana (`GH`): Ghana Poison Control Centre (GHS / Ridge Hospital, Accra)
    `020 222 2174` / `+233 20 222 2174`, National Ambulance `193` & `112`
    (`alsoShowEmergencyNumber = true`). -/
def directoryGH : CountryDirectoryEntry :=
  { countryCode := "GH"
    emergencyNumbers := ["193", "112"]
    medicalEmergencyNumber := "193"
    lines :=
      [ { name := "Ghana Poison Control Centre (GHS / Ridge Hospital, Accra)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0202222174"
          numberInternationalDigits := some "233202222174"
          verified := true
          sourceTier := .directory
          is24h := none
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem gh_directory_valid : validCountryEntry directoryGH := by
  simp [validCountryEntry, directoryGH, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Nigeria (`NG`): Unified Emergency `112` (NCC / NEMSAS); NAFDAC enquiries `0700 162 3322`
    (`fallbackService`); no dedicated 24/7 national lay poison hotline confirmed. -/
def directoryNG : CountryDirectoryEntry :=
  { countryCode := "NG"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "NAFDAC Enquiries / Poison Information Support"
          kind := .fallbackService
          numberNationalDigits := some "07001623322"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := none
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 112 (NCC/NEMSAS emergency ambulance) or go to the nearest hospital emergency department."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem ng_directory_valid : validCountryEntry directoryNG := by
  simp [validCountryEntry, directoryNG, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Ethiopia (`ET`): Dedicated Ambulance `907` / National Emergency `911`; hospital-based
    toxicology (e.g. AaBET Hospital, Addis Ababa; `publicLineAvailable = false`). -/
def directoryET : CountryDirectoryEntry :=
  { countryCode := "ET"
    emergencyNumbers := ["907", "911"]
    medicalEmergencyNumber := "907"
    lines := []
    publicLineAvailable := false
    ifNoPublicLine := some "Call 907 (Ambulance) or 911 and go immediately to the nearest hospital emergency department (e.g., AaBET Hospital)."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem et_directory_valid : validCountryEntry directoryET := by
  simp [validCountryEntry, directoryET, poisonLines]

/-- Kuwait (`KW`): Poison Control Center `1804774` (`e.gov.kw`), Emergency `112`. -/
def directoryKW : CountryDirectoryEntry :=
  { countryCode := "KW"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Kuwait Poison Control Center"
          kind := .publicPoisonLine
          numberNationalDigits := some "1804774"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem kw_directory_valid : validCountryEntry directoryKW := by
  simp [validCountryEntry, directoryKW, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Bahrain (`BH`): General Emergency `999` (`publicLineAvailable = false`). -/
def directoryBH : CountryDirectoryEntry :=
  { countryCode := "BH"
    emergencyNumbers := ["999"]
    medicalEmergencyNumber := "999"
    lines := []
    publicLineAvailable := false
    ifNoPublicLine := some "Call 999 for emergency ambulance or go immediately to the nearest Emergency Department."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem bh_directory_valid : validCountryEntry directoryBH := by
  simp [validCountryEntry, directoryBH, poisonLines]

/-- Lebanon (`LB`): Lebanese Red Cross Ambulance `140`, USJ Centre Antipoison
    (`01 421 265` / `+961 1 421265`, `who.int`) and AUBMC (`01 350 000`). -/
def directoryLB : CountryDirectoryEntry :=
  { countryCode := "LB"
    emergencyNumbers := ["140"]
    medicalEmergencyNumber := "140"
    lines :=
      [ { name := "USJ Centre Antipoison (Beirut)"
          kind := .publicPoisonLine
          numberNationalDigits := some "01421265"
          numberInternationalDigits := some "9611421265"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none }
      , { name := "AUBMC Emergency / Poison Support (Beirut)"
          kind := .publicPoisonLine
          numberNationalDigits := some "01350000"
          numberInternationalDigits := some "9611350000"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem lb_directory_valid : validCountryEntry directoryLB := by
  simp [validCountryEntry, directoryLB, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Iran (`IR`): EMS Ambulance `115`, National Food and Drug / Poison Information Center
    (DPIC) `190` and `1490`. -/
def directoryIR : CountryDirectoryEntry :=
  { countryCode := "IR"
    emergencyNumbers := ["115"]
    medicalEmergencyNumber := "115"
    lines :=
      [ { name := "Iran National Drug & Poison Information Center (DPIC 190)"
          kind := .publicPoisonLine
          numberNationalDigits := some "190"
          numberInternationalDigits := none
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none }
      , { name := "Iran National Drug & Poison Information Center (DPIC 1490)"
          kind := .publicPoisonLine
          numberNationalDigits := some "1490"
          numberInternationalDigits := none
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem ir_directory_valid : validCountryEntry directoryIR := by
  simp [validCountryEntry, directoryIR, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Senegal (`SN`): SAMU National `1515` (24/7 toll-free), Centre Antipoison Dakar
    (`33 825 70 18` / `+221 33 825 70 18`, `cousenegal.sn`). -/
def directorySN : CountryDirectoryEntry :=
  { countryCode := "SN"
    emergencyNumbers := ["1515"]
    medicalEmergencyNumber := "1515"
    lines :=
      [ { name := "Centre Antipoison du Sénégal (Dakar)"
          kind := .publicPoisonLine
          numberNationalDigits := some "338257018"
          numberInternationalDigits := some "221338257018"
          verified := true
          sourceTier := .ownSite
          is24h := none
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem sn_directory_valid : validCountryEntry directorySN := by
  simp [validCountryEntry, directorySN, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Zimbabwe (`ZW`): Ambulance `994` / `999`; DaTIS (University of Zimbabwe / Parirenyatwa
    Hospital, Harare) is WHO-recognized (`publicLineAvailable = false` until direct public
    number is verified). -/
def directoryZW : CountryDirectoryEntry :=
  { countryCode := "ZW"
    emergencyNumbers := ["994", "999"]
    medicalEmergencyNumber := "994"
    lines := []
    publicLineAvailable := false
    ifNoPublicLine := some "Call 994 (or 999) for emergency ambulance or go immediately to the nearest hospital emergency department (e.g., Parirenyatwa Hospital)."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem zw_directory_valid : validCountryEntry directoryZW := by
  simp [validCountryEntry, directoryZW, poisonLines]

/-- Tanzania (`TZ`): General / Ambulance Emergency `112` (Police `999`), hospital ED fallback. -/
def directoryTZ : CountryDirectoryEntry :=
  { countryCode := "TZ"
    emergencyNumbers := ["112", "999"]
    medicalEmergencyNumber := "112"
    lines := []
    publicLineAvailable := false
    ifNoPublicLine := some "Call 112 and proceed immediately to the nearest hospital emergency department."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem tz_directory_valid : validCountryEntry directoryTZ := by
  simp [validCountryEntry, directoryTZ, poisonLines]

/-- Sudan (`SD`): Unified Emergency `999`, hospital ED fallback (critical PPD hair dye airway care). -/
def directorySD : CountryDirectoryEntry :=
  { countryCode := "SD"
    emergencyNumbers := ["999"]
    medicalEmergencyNumber := "999"
    lines := []
    publicLineAvailable := false
    ifNoPublicLine := some "Call 999 or proceed immediately to the nearest functioning hospital emergency department."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem sd_directory_valid : validCountryEntry directorySD := by
  simp [validCountryEntry, directorySD, poisonLines]

/-- Serbia (`RS`): VMA National Poison Control Center (Belgrade) 24/7 duty toxicologist
    `011 3608 440` / `+381 11 3608 440` (`mod.gov.rs`), Ambulance `194` & `112`. -/
def directoryRS : CountryDirectoryEntry :=
  { countryCode := "RS"
    emergencyNumbers := ["194", "112"]
    medicalEmergencyNumber := "194"
    lines :=
      [ { name := "Nacionalni centar za kontrolu trovanja - VMA (Belgrade)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0113608440"
          numberInternationalDigits := some "381113608440"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem rs_directory_valid : validCountryEntry directoryRS := by
  simp [validCountryEntry, directoryRS, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Ukraine (`UA`): Ambulance `103` & Unified `112`, hospital ED fallback. -/
def directoryUA : CountryDirectoryEntry :=
  { countryCode := "UA"
    emergencyNumbers := ["103", "112"]
    medicalEmergencyNumber := "103"
    lines := []
    publicLineAvailable := false
    ifNoPublicLine := some "Call 103 (Ambulance) or 112 immediately."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem ua_directory_valid : validCountryEntry directoryUA := by
  simp [validCountryEntry, directoryUA, poisonLines]

/-- Albania (`AL`): Ambulance `127` & Unified `112`, hospital ED fallback. -/
def directoryAL : CountryDirectoryEntry :=
  { countryCode := "AL"
    emergencyNumbers := ["127", "112"]
    medicalEmergencyNumber := "127"
    lines := []
    publicLineAvailable := false
    ifNoPublicLine := some "Call 127 (Ambulance) or 112 immediately."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem al_directory_valid : validCountryEntry directoryAL := by
  simp [validCountryEntry, directoryAL, poisonLines]

/-- Georgia (`GE`): Unified Emergency `112`, hospital ED fallback. -/
def directoryGE : CountryDirectoryEntry :=
  { countryCode := "GE"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines := []
    publicLineAvailable := false
    ifNoPublicLine := some "Call 112 immediately for emergency medical services."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem ge_directory_valid : validCountryEntry directoryGE := by
  simp [validCountryEntry, directoryGE, poisonLines]

/-- Bosnia and Herzegovina (`BA`): Ambulance `124` / Unified `112`. -/
def directoryBA : CountryDirectoryEntry :=
  { countryCode := "BA", emergencyNumbers := ["124", "112"], medicalEmergencyNumber := "124",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 124 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ba_directory_valid : validCountryEntry directoryBA := by
  simp [validCountryEntry, directoryBA, poisonLines]

/-- North Macedonia (`MK`): Ambulance `194` / Unified `112`. -/
def directoryMK : CountryDirectoryEntry :=
  { countryCode := "MK", emergencyNumbers := ["194", "112"], medicalEmergencyNumber := "194",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 194 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mk_directory_valid : validCountryEntry directoryMK := by
  simp [validCountryEntry, directoryMK, poisonLines]

/-- Montenegro (`ME`): Ambulance `124` / Unified `112`. -/
def directoryME : CountryDirectoryEntry :=
  { countryCode := "ME", emergencyNumbers := ["124", "112"], medicalEmergencyNumber := "124",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 124 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem me_directory_valid : validCountryEntry directoryME := by
  simp [validCountryEntry, directoryME, poisonLines]

/-- Moldova (`MD`): Unified Emergency `112` (legacy 903 integrated into 112). -/
def directoryMD : CountryDirectoryEntry :=
  { countryCode := "MD", emergencyNumbers := ["112"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 immediately for emergency medical services.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem md_directory_valid : validCountryEntry directoryMD := by
  simp [validCountryEntry, directoryMD, poisonLines]

/-- Armenia (`AM`): Ambulance `103` / Rescue `911` & `112`. -/
def directoryAM : CountryDirectoryEntry :=
  { countryCode := "AM", emergencyNumbers := ["103", "911", "112"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) or 911/112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem am_directory_valid : validCountryEntry directoryAM := by
  simp [validCountryEntry, directoryAM, poisonLines]

/-- Azerbaijan (`AZ`): Ambulance `103` / Unified `112`. -/
def directoryAZ : CountryDirectoryEntry :=
  { countryCode := "AZ", emergencyNumbers := ["103", "112"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem az_directory_valid : validCountryEntry directoryAZ := by
  simp [validCountryEntry, directoryAZ, poisonLines]

/-- Iraq (`IQ`): Ambulance `122`, hospital ED fallback. -/
def directoryIQ : CountryDirectoryEntry :=
  { countryCode := "IQ", emergencyNumbers := ["122"], medicalEmergencyNumber := "122",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 122 (Ambulance) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem iq_directory_valid : validCountryEntry directoryIQ := by
  simp [validCountryEntry, directoryIQ, poisonLines]

/-- Palestine (`PS`): PRCS Ambulance `101`, An-Najah Poison Control and Drug Information
    Center (PCDIC, Nablus) 24/7 toll-free `1800 500 000` (`najah.edu`, `who.int`) & `+970 9 234 5113`. -/
def directoryPS : CountryDirectoryEntry :=
  { countryCode := "PS"
    emergencyNumbers := ["101"]
    medicalEmergencyNumber := "101"
    lines :=
      [ { name := "An-Najah Poison Control and Drug Information Center (PCDIC, Nablus)"
          kind := .publicPoisonLine
          numberNationalDigits := some "1800500000"
          numberInternationalDigits := some "97092345113"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem ps_directory_valid : validCountryEntry directoryPS := by
  simp [validCountryEntry, directoryPS, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Uganda (`UG`): Emergency `999` / `112`, hospital ED fallback. -/
def directoryUG : CountryDirectoryEntry :=
  { countryCode := "UG", emergencyNumbers := ["999", "112"], medicalEmergencyNumber := "999",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 999 or 112 and go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ug_directory_valid : validCountryEntry directoryUG := by
  simp [validCountryEntry, directoryUG, poisonLines]

/-- Rwanda (`RW`): SAMU Ambulance `912` / General `112`. -/
def directoryRW : CountryDirectoryEntry :=
  { countryCode := "RW", emergencyNumbers := ["912", "112"], medicalEmergencyNumber := "912",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 912 (SAMU Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem rw_directory_valid : validCountryEntry directoryRW := by
  simp [validCountryEntry, directoryRW, poisonLines]

/-- Cameroon (`CM`): SAMU `119` / Mobile `112`. -/
def directoryCM : CountryDirectoryEntry :=
  { countryCode := "CM", emergencyNumbers := ["119", "112"], medicalEmergencyNumber := "119",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 119 (SAMU) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem cm_directory_valid : validCountryEntry directoryCM := by
  simp [validCountryEntry, directoryCM, poisonLines]

/-- Côte d'Ivoire (`CI`): SAMU `185` / Fire `180`. -/
def directoryCI : CountryDirectoryEntry :=
  { countryCode := "CI", emergencyNumbers := ["185", "180"], medicalEmergencyNumber := "185",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 185 (SAMU) or 180 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ci_directory_valid : validCountryEntry directoryCI := by
  simp [validCountryEntry, directoryCI, poisonLines]

/-- Namibia (`NA`): Universal Mobile `112` (no single nationwide state ambulance number). -/
def directoryNA : CountryDirectoryEntry :=
  { countryCode := "NA", emergencyNumbers := ["112", "10111"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 (mobile emergency) or local ambulance/hospital emergency department immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem na_directory_valid : validCountryEntry directoryNA := by
  simp [validCountryEntry, directoryNA, poisonLines]

/-- Botswana (`BW`): Toll-free Ambulance `997` / Medical Rescue `911`. -/
def directoryBW : CountryDirectoryEntry :=
  { countryCode := "BW", emergencyNumbers := ["997", "911", "112"], medicalEmergencyNumber := "997",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 997 (Ambulance) or 911 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem bw_directory_valid : validCountryEntry directoryBW := by
  simp [validCountryEntry, directoryBW, poisonLines]

/-- Mauritius (`MU`): SAMU Ambulance `114` / General `999` & `112`. -/
def directoryMU : CountryDirectoryEntry :=
  { countryCode := "MU", emergencyNumbers := ["114", "999", "112"], medicalEmergencyNumber := "114",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 114 (SAMU Ambulance) or 999 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mu_directory_valid : validCountryEntry directoryMU := by
  simp [validCountryEntry, directoryMU, poisonLines]

/-- **Cross-EMEA `114` Semantics Theorem (`TR` vs. `MU`)**:
    In Turkey, `114` is the UZEM National Poison Information Center (while `112` is Ambulance),
    whereas in Mauritius, `114` is the SAMU Medical Emergency Ambulance! -/
theorem tr_114_is_poison_centre_while_mu_114_is_ambulance :
    directoryTR.medicalEmergencyNumber = "112" ∧
    "114" ∈ allowedNumberDigits (some directoryTR) ∧
    directoryMU.medicalEmergencyNumber = "114" := by
  decide

/-! ## EMEA Expansion Batch 5: Microstates, Eastern Europe, MENA & Southern/West Africa (`AD`, `MC`, `SM`, `BY`, `LY`, `SY`, `YE`, `ZM`, `MZ`, `AO`, `MG`, `MW`, `ML`, `BJ`, `CV`) -/

/-- Andorra (`AD`): SUM Medical Emergency `116` / General `112` / Fire `118`. -/
def directoryAD : CountryDirectoryEntry :=
  { countryCode := "AD", emergencyNumbers := ["116", "112", "118"], medicalEmergencyNumber := "116",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 116 (SUM Medical Emergency) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ad_directory_valid : validCountryEntry directoryAD := by
  simp [validCountryEntry, directoryAD, poisonLines]

/-- Monaco (`MC`): Sapeurs-Pompiers Medical Emergency `18` / `112` (French `15` does NOT apply!). -/
def directoryMC : CountryDirectoryEntry :=
  { countryCode := "MC", emergencyNumbers := ["18", "112"], medicalEmergencyNumber := "18",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 18 or 112 (Sapeurs-Pompiers / Medical Emergency) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mc_directory_valid : validCountryEntry directoryMC := by
  simp [validCountryEntry, directoryMC, poisonLines]

/-- **Cross-Border Monaco vs. France Emergency Theorem**:
    France routes medical emergencies to `15` (SAMU), whereas neighbouring Monaco routes medical
    emergencies to `18` / `112` and excludes `15` from its allowlist! -/
theorem mc_uses_18_not_french_15 :
    directoryFR.medicalEmergencyNumber = "15" ∧
    directoryMC.medicalEmergencyNumber = "18" ∧
    "15" ∉ allowedNumberDigits (some directoryMC) := by
  decide

/-- San Marino (`SM`): Medical Emergency `118` / `112`. -/
def directorySM : CountryDirectoryEntry :=
  { countryCode := "SM", emergencyNumbers := ["118", "112"], medicalEmergencyNumber := "118",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 118 (Medical Emergency) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem sm_directory_valid : validCountryEntry directorySM := by
  simp [validCountryEntry, directorySM, poisonLines]

/-- Belarus (`BY`): Ambulance `103` / Unified `112`. -/
def directoryBY : CountryDirectoryEntry :=
  { countryCode := "BY", emergencyNumbers := ["103", "112"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem by_directory_valid : validCountryEntry directoryBY := by
  simp [validCountryEntry, directoryBY, poisonLines]

/-- Libya (`LY`): Ambulance `193` / Unified `1515` / EMSC `1412` (`emsc.gov.ly`). -/
def directoryLY : CountryDirectoryEntry :=
  { countryCode := "LY", emergencyNumbers := ["193", "1515", "1412"], medicalEmergencyNumber := "193",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 193 (Ambulance), 1515, or 1412 (EMSC) and go to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ly_directory_valid : validCountryEntry directoryLY := by
  simp [validCountryEntry, directoryLY, poisonLines]

/-- Syria (`SY`): Ambulance `110` (`112` is Police and `113` is Fire — NOT medical!). -/
def directorySY : CountryDirectoryEntry :=
  { countryCode := "SY", emergencyNumbers := ["110"], medicalEmergencyNumber := "110",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 110 (Ambulance) or go immediately to the nearest university hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem sy_directory_valid : validCountryEntry directorySY := by
  simp [validCountryEntry, directorySY, poisonLines]

/-- **Syria `110` Ambulance vs. `112` Police / `113` Fire Safety Theorem**:
    Unlike Europe, `112` in Syria is Police and `113` is Fire; medical emergencies route
    strictly to `110`, and neither `112` nor `113` appears in `directorySY.emergencyNumbers`. -/
theorem sy_110_ambulance_and_112_excluded_as_police :
    directorySY.medicalEmergencyNumber = "110" ∧
    "110" ∈ allowedNumberDigits (some directorySY) ∧
    "112" ∉ directorySY.emergencyNumbers ∧
    "113" ∉ directorySY.emergencyNumbers := by
  decide

/-- Yemen (`YE`): Ambulance `191` / WHO-EU pre-hospital Aden `195`, hospital ED fallback. -/
def directoryYE : CountryDirectoryEntry :=
  { countryCode := "YE", emergencyNumbers := ["191", "195"], medicalEmergencyNumber := "191",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 191 (Ambulance) or 195 (Aden emergency) and transport immediately to the nearest functioning hospital.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ye_directory_valid : validCountryEntry directoryYE := by
  simp [validCountryEntry, directoryYE, poisonLines]

/-- Zambia (`ZM`): Ambulance `992` / General `991` & `112`, hospital ED fallback. -/
def directoryZM : CountryDirectoryEntry :=
  { countryCode := "ZM", emergencyNumbers := ["992", "991", "112"], medicalEmergencyNumber := "992",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 992 (Ambulance) or 112 and go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem zm_directory_valid : validCountryEntry directoryZM := by
  simp [validCountryEntry, directoryZM, poisonLines]

/-- Mozambique (`MZ`): Ambulance `198` / `112`, hospital ED fallback. -/
def directoryMZ : CountryDirectoryEntry :=
  { countryCode := "MZ", emergencyNumbers := ["198", "112"], medicalEmergencyNumber := "198",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 198 (Ambulance) or 112 and go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mz_directory_valid : validCountryEntry directoryMZ := by
  simp [validCountryEntry, directoryMZ, poisonLines]

/-- Angola (`AO`): Emergency `112` / `115` + WHO-listed CIMETOX (*Centro de Investigação e
    Informação de Medicamentos e Toxicologia*, Malanje — `who.int` / `urnm.edu.ao`):
    `+244 912 225 301` and `+244 943 002 006`. -/
def directoryAO : CountryDirectoryEntry :=
  { countryCode := "AO"
    emergencyNumbers := ["112", "115"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "CIMETOX Angola — Centro de Investigação e Informação de Medicamentos e Toxicologia (Line 1)"
          kind := .publicPoisonLine
          numberNationalDigits := some "912225301"
          numberInternationalDigits := some "244912225301"
          verified := true
          sourceTier := .directory
          is24h := none
          openHours := none }
      , { name := "CIMETOX Angola — Centro de Investigação e Informação de Medicamentos e Toxicologia (Line 2)"
          kind := .publicPoisonLine
          numberNationalDigits := some "943002006"
          numberInternationalDigits := some "244943002006"
          verified := true
          sourceTier := .directory
          is24h := none
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem ao_directory_valid : validCountryEntry directoryAO := by
  simp [validCountryEntry, directoryAO, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Madagascar (`MG`): Ambulance `118` / Mobile `112`. -/
def directoryMG : CountryDirectoryEntry :=
  { countryCode := "MG", emergencyNumbers := ["118", "112"], medicalEmergencyNumber := "118",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 118 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mg_directory_valid : validCountryEntry directoryMG := by
  simp [validCountryEntry, directoryMG, poisonLines]

/-- Malawi (`MW`): Ambulance `998` / `997`. -/
def directoryMW : CountryDirectoryEntry :=
  { countryCode := "MW", emergencyNumbers := ["998", "997"], medicalEmergencyNumber := "998",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 998 (Ambulance) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mw_directory_valid : validCountryEntry directoryMW := by
  simp [validCountryEntry, directoryMW, poisonLines]

/-- Mali (`ML`): Medical Emergency `15` / `112`. -/
def directoryML : CountryDirectoryEntry :=
  { countryCode := "ML", emergencyNumbers := ["15", "112"], medicalEmergencyNumber := "15",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 15 (Medical Emergency) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ml_directory_valid : validCountryEntry directoryML := by
  simp [validCountryEntry, directoryML, poisonLines]

/-- Benin (`BJ`): SAMU Medical Emergency `112` (`arcep.bj`). -/
def directoryBJ : CountryDirectoryEntry :=
  { countryCode := "BJ", emergencyNumbers := ["112"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 (SAMU Medical Emergency) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem bj_directory_valid : validCountryEntry directoryBJ := by
  simp [validCountryEntry, directoryBJ, poisonLines]

/-- Cabo Verde (`CV`): Hospitals / Medical Emergency `130` / `112`. -/
def directoryCV : CountryDirectoryEntry :=
  { countryCode := "CV", emergencyNumbers := ["130", "112"], medicalEmergencyNumber := "130",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 130 (Medical Emergency) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem cv_directory_valid : validCountryEntry directoryCV := by
  simp [validCountryEntry, directoryCV, poisonLines]

/-! ## EMEA Expansion Batch 6: Completing 100% of Europe (`RU`, `VA`) + 13 Sub-Saharan African Countries (`CD`, `CG`, `BF`, `NE`, `TD`, `TG`, `SL`, `LR`, `GN`, `GM`, `MR`, `GA`, `SO`) -/

/-- Russia (`RU`): Ambulance `103` / Unified `112`. -/
def directoryRU : CountryDirectoryEntry :=
  { countryCode := "RU", emergencyNumbers := ["103", "112"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ru_directory_valid : validCountryEntry directoryRU := by
  simp [validCountryEntry, directoryRU, poisonLines]

/-- Vatican City (`VA`): Medical Emergency `118` / `112` (Italian 118 / Rome CAV network). -/
def directoryVA : CountryDirectoryEntry :=
  { countryCode := "VA", emergencyNumbers := ["118", "112"], medicalEmergencyNumber := "118",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 118 (Medical Emergency) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem va_directory_valid : validCountryEntry directoryVA := by
  simp [validCountryEntry, directoryVA, poisonLines]

/-- Democratic Republic of the Congo (`CD`): General Emergency `112` / Fire `118`,
    no universal state ambulance hotline — direct hospital emergency transport fallback. -/
def directoryCD : CountryDirectoryEntry :=
  { countryCode := "CD", emergencyNumbers := ["112", "118"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 or transport the patient immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem cd_directory_valid : validCountryEntry directoryCD := by
  simp [validCountryEntry, directoryCD, poisonLines]

/-- Republic of the Congo (`CG`): Fire/Rescue `118` / Police `117`, hospital ED fallback. -/
def directoryCG : CountryDirectoryEntry :=
  { countryCode := "CG", emergencyNumbers := ["118", "117"], medicalEmergencyNumber := "118",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 118 (Rescue) or transport the patient immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem cg_directory_valid : validCountryEntry directoryCG := by
  simp [validCountryEntry, directoryCG, poisonLines]

/-- Burkina Faso (`BF`): Sapeurs-Pompiers / Ambulance `18` / Mobile `112`. -/
def directoryBF : CountryDirectoryEntry :=
  { countryCode := "BF", emergencyNumbers := ["18", "112"], medicalEmergencyNumber := "18",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 18 (Sapeurs-Pompiers / Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem bf_directory_valid : validCountryEntry directoryBF := by
  simp [validCountryEntry, directoryBF, poisonLines]

/-- Niger (`NE`): Ambulance `15` / Fire `18`. -/
def directoryNE : CountryDirectoryEntry :=
  { countryCode := "NE", emergencyNumbers := ["15", "18"], medicalEmergencyNumber := "15",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 15 (Medical Emergency) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ne_directory_valid : validCountryEntry directoryNE := by
  simp [validCountryEntry, directoryNE, poisonLines]

/-- Chad (`TD`): N'Djamena Ambulance `2251-4242` / Fire `18`. -/
def directoryTD : CountryDirectoryEntry :=
  { countryCode := "TD", emergencyNumbers := ["22514242", "18"], medicalEmergencyNumber := "22514242",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 2251-4242 (Ambulance) or 18 and go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem td_directory_valid : validCountryEntry directoryTD := by
  simp [validCountryEntry, directoryTD, poisonLines]

/-- Togo (`TG`): Medical Ambulance `8200` / Fire `118`. -/
def directoryTG : CountryDirectoryEntry :=
  { countryCode := "TG", emergencyNumbers := ["8200", "118"], medicalEmergencyNumber := "8200",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 8200 (Ambulance) or 118 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem tg_directory_valid : validCountryEntry directoryTG := by
  simp [validCountryEntry, directoryTG, poisonLines]

/-- Sierra Leone (`SL`): Toll-free NEMS National Ambulance `117` / `999`. -/
def directorySL : CountryDirectoryEntry :=
  { countryCode := "SL", emergencyNumbers := ["117", "999"], medicalEmergencyNumber := "117",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 117 (NEMS National Ambulance) or 999 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem sl_directory_valid : validCountryEntry directorySL := by
  simp [validCountryEntry, directorySL, poisonLines]

/-- **Cross-EMEA `117` Semantics Theorem (`SL` vs. `CG`)**:
    In Sierra Leone `117` is the toll-free NEMS Medical Ambulance, whereas in Congo-Brazzaville
    (and Switzerland/Togo) `117` is Police while `118` is Rescue! -/
theorem sl_117_nems_ambulance_contrast :
    directorySL.medicalEmergencyNumber = "117" ∧
    directoryCG.medicalEmergencyNumber = "118" ∧
    directoryCH.medicalEmergencyNumber = "144" := by
  decide

/-- Liberia (`LR`): Universal Emergency `911` / MOH 24/7 National Ambulance `5888`. -/
def directoryLR : CountryDirectoryEntry :=
  { countryCode := "LR", emergencyNumbers := ["911", "5888"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 or 5888 (MOH Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem lr_directory_valid : validCountryEntry directoryLR := by
  simp [validCountryEntry, directoryLR, poisonLines]

/-- Guinea (`GN`): Ambulance `442 020` / Fire `1717`. -/
def directoryGN : CountryDirectoryEntry :=
  { countryCode := "GN", emergencyNumbers := ["442020", "1717"], medicalEmergencyNumber := "442020",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 442 020 (Ambulance) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem gn_directory_valid : validCountryEntry directoryGN := by
  simp [validCountryEntry, directoryGN, poisonLines]

/-- The Gambia (`GM`): Medical / Ambulance `116` / `117` (`gambia.gov.gm`). -/
def directoryGM : CountryDirectoryEntry :=
  { countryCode := "GM", emergencyNumbers := ["116", "117"], medicalEmergencyNumber := "116",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 116 or 117 (Medical / Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem gm_directory_valid : validCountryEntry directoryGM := by
  simp [validCountryEntry, directoryGM, poisonLines]

/-- Mauritania (`MR`): Ambulance / Medical Transport `118`. -/
def directoryMR : CountryDirectoryEntry :=
  { countryCode := "MR", emergencyNumbers := ["118"], medicalEmergencyNumber := "118",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 118 (Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mr_directory_valid : validCountryEntry directoryMR := by
  simp [validCountryEntry, directoryMR, poisonLines]

/-- Gabon (`GA`): SAMU `1300` / Samu Social Gabonais `1488` / Fire `18`. -/
def directoryGA : CountryDirectoryEntry :=
  { countryCode := "GA", emergencyNumbers := ["1300", "1488", "18"], medicalEmergencyNumber := "1300",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 1300 (SAMU) or 1488 (Samu Social) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ga_directory_valid : validCountryEntry directoryGA := by
  simp [validCountryEntry, directoryGA, poisonLines]

/-- Somalia (`SO`): Aamin Ambulance `999` / Somali Red Crescent `446`. -/
def directorySO : CountryDirectoryEntry :=
  { countryCode := "SO", emergencyNumbers := ["999", "446"], medicalEmergencyNumber := "999",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 999 (Ambulance) or 446 (Red Crescent) and go to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem so_directory_valid : validCountryEntry directorySO := by
  simp [validCountryEntry, directorySO, poisonLines]

/-! ## EMEA Final Batch: Completing 100% of All 54 African States & All 117 UN/Observer EMEA Sovereign States (`GW`, `GQ`, `CF`, `SS`, `ER`, `DJ`, `BI`, `LS`, `SZ`, `SC`, `KM`, `ST`) -/

/-- Guinea-Bissau (`GW`): Emergency `112` / `119`, hospital ED fallback. -/
def directoryGW : CountryDirectoryEntry :=
  { countryCode := "GW", emergencyNumbers := ["112", "119"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 or 119 and go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem gw_directory_valid : validCountryEntry directoryGW := by
  simp [validCountryEntry, directoryGW, poisonLines]

/-- Equatorial Guinea (`GQ`): Emergency `112` / `115`, hospital ED fallback. -/
def directoryGQ : CountryDirectoryEntry :=
  { countryCode := "GQ", emergencyNumbers := ["112", "115"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 or 115 and go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem gq_directory_valid : validCountryEntry directoryGQ := by
  simp [validCountryEntry, directoryGQ, poisonLines]

/-- Central African Republic (`CF`): Bangui Ambulance `1220` / `117`, direct hospital ED transport fallback. -/
def directoryCF : CountryDirectoryEntry :=
  { countryCode := "CF", emergencyNumbers := ["1220", "117"], medicalEmergencyNumber := "1220",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 1220 (Bangui Ambulance) or transport immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem cf_directory_valid : validCountryEntry directoryCF := by
  simp [validCountryEntry, directoryCF, poisonLines]

/-- South Sudan (`SS`): Emergency / Ambulance `999`, hospital ED fallback. -/
def directorySS : CountryDirectoryEntry :=
  { countryCode := "SS", emergencyNumbers := ["999"], medicalEmergencyNumber := "999",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 999 or transport immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ss_directory_valid : validCountryEntry directorySS := by
  simp [validCountryEntry, directorySS, poisonLines]

/-- Eritrea (`ER`): Ambulance `114` (`113` Police, `116` Fire). -/
def directoryER : CountryDirectoryEntry :=
  { countryCode := "ER", emergencyNumbers := ["114"], medicalEmergencyNumber := "114",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 114 (Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem er_directory_valid : validCountryEntry directoryER := by
  simp [validCountryEntry, directoryER, poisonLines]

/-- Djibouti (`DJ`): Ambulance `19` / Fire `18`. -/
def directoryDJ : CountryDirectoryEntry :=
  { countryCode := "DJ", emergencyNumbers := ["19", "18"], medicalEmergencyNumber := "19",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 19 (Ambulance) or 18 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem dj_directory_valid : validCountryEntry directoryDJ := by
  simp [validCountryEntry, directoryDJ, poisonLines]

/-- Burundi (`BI`): Emergency `112` / Red Cross `109`. -/
def directoryBI : CountryDirectoryEntry :=
  { countryCode := "BI", emergencyNumbers := ["112", "109"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 or 109 (Red Cross) and go to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem bi_directory_valid : validCountryEntry directoryBI := by
  simp [validCountryEntry, directoryBI, poisonLines]

/-- Lesotho (`LS`): Ambulance `122` / Mobile `112` (`123` is Police!). -/
def directoryLS : CountryDirectoryEntry :=
  { countryCode := "LS", emergencyNumbers := ["122", "112"], medicalEmergencyNumber := "122",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 122 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ls_directory_valid : validCountryEntry directoryLS := by
  simp [validCountryEntry, directoryLS, poisonLines]

/-- **Cross-Africa `122` vs. `123` Ambulance Swap Theorem (`LS` vs. `EG`)**:
    In Lesotho `122` is Ambulance (while `123` is Police), whereas in Egypt `123` is
    Ambulance (and in Iraq `122` is Ambulance)! -/
theorem ls_122_vs_eg_123_ambulance_swap :
    directoryLS.medicalEmergencyNumber = "122" ∧
    "123" ∉ directoryLS.emergencyNumbers ∧
    directoryEG.medicalEmergencyNumber = "123" ∧
    directoryIQ.medicalEmergencyNumber = "122" := by
  decide

/-- Eswatini (`SZ`): EMS Ambulance `977` / General `999`. -/
def directorySZ : CountryDirectoryEntry :=
  { countryCode := "SZ", emergencyNumbers := ["977", "999"], medicalEmergencyNumber := "977",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 977 (EMS Ambulance) or 999 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem sz_directory_valid : validCountryEntry directorySZ := by
  simp [validCountryEntry, directorySZ, poisonLines]

/-- Seychelles (`SC`): Dedicated Ambulance `151` / General `999`. -/
def directorySC : CountryDirectoryEntry :=
  { countryCode := "SC", emergencyNumbers := ["151", "999"], medicalEmergencyNumber := "151",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 151 (Ambulance) or 999 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem sc_directory_valid : validCountryEntry directorySC := by
  simp [validCountryEntry, directorySC, poisonLines]

/-- Comoros (`KM`): Universal Dispatch `17` / Local Ambulance `772-03-73`. -/
def directoryKM : CountryDirectoryEntry :=
  { countryCode := "KM", emergencyNumbers := ["17", "7720373"], medicalEmergencyNumber := "17",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 17 or 772-03-73 (Ambulance) and go immediately to the nearest hospital.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem km_directory_valid : validCountryEntry directoryKM := by
  simp [validCountryEntry, directoryKM, poisonLines]

/-- São Tomé and Príncipe (`ST`): Universal Emergency `112`. -/
def directoryST : CountryDirectoryEntry :=
  { countryCode := "ST", emergencyNumbers := ["112"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem st_directory_valid : validCountryEntry directoryST := by
  simp [validCountryEntry, directoryST, poisonLines]

/-! ## EMEA Transcontinental & Autonomous Territories Batch (`KZ`, `XK`, `FO`, `GL`, `GI`, `JE`, `GG`, `IM`, `AX`, `SJ`, `RE`, `YT`, `SH`, `EH`) -/

/-- Kazakhstan (`KZ` — transcontinental Europe/EMEA): Ambulance `103` / Unified `112`. -/
def directoryKZ : CountryDirectoryEntry :=
  { countryCode := "KZ", emergencyNumbers := ["103", "112"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem kz_directory_valid : validCountryEntry directoryKZ := by
  simp [validCountryEntry, directoryKZ, poisonLines]

/-- Kosovo (`XK`): Ambulance `194` / Unified `112`, hospital ED fallback. -/
def directoryXK : CountryDirectoryEntry :=
  { countryCode := "XK", emergencyNumbers := ["194", "112"], medicalEmergencyNumber := "194",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 194 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem xk_directory_valid : validCountryEntry directoryXK := by
  simp [validCountryEntry, directoryXK, poisonLines]

/-- Faroe Islands (`FO`): Emergency `112`, on-call medical `1870`, and 24/7 cross-border
    poison advice via Danish Giftlinjen (`+45 82 12 12 12`, international-only dial fallback!). -/
def directoryFO : CountryDirectoryEntry :=
  { countryCode := "FO"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Giftlinjen (Denmark — serving Faroe Islands 24/7)"
          kind := .publicPoisonLine
          numberNationalDigits := none
          numberInternationalDigits := some "4582121212"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "Læknavaktin (Faroe Islands after-hours medical)"
          kind := .fallbackService
          numberNationalDigits := some "1870"
          numberInternationalDigits := none
          verified := true
          sourceTier := .directory
          is24h := none
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem fo_directory_valid : validCountryEntry directoryFO := by
  simp [validCountryEntry, directoryFO, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Greenland (`GL`): Universal Emergency `112`, local health centre / Queen Ingrid's Hospital fallback. -/
def directoryGL : CountryDirectoryEntry :=
  { countryCode := "GL", emergencyNumbers := ["112"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 or contact your local health centre / Queen Ingrid's Hospital immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem gl_directory_valid : validCountryEntry directoryGL := by
  simp [validCountryEntry, directoryGL, poisonLines]

/-- Gibraltar (`GI`): Emergency `999` / `112` + **GHA `111`** (`gha.gi`, free 24/7 medical advice,
    mirroring UK NHS 111!). -/
def directoryGI : CountryDirectoryEntry :=
  { countryCode := "GI"
    emergencyNumbers := ["999", "112"]
    medicalEmergencyNumber := "999"
    lines :=
      [ { name := "Gibraltar Health Authority (GHA) 111"
          kind := .fallbackService
          numberNationalDigits := some "111"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 999 (or 112) in emergencies, or GHA 111 for 24/7 non-emergency medical advice."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem gi_directory_valid : validCountryEntry directoryGI := by
  simp [validCountryEntry, directoryGI, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Jersey (`JE` — Crown Dependency): Emergency `999` / `112` (**NO UK NHS `111`**!). -/
def directoryJE : CountryDirectoryEntry :=
  { countryCode := "JE", emergencyNumbers := ["999", "112"], medicalEmergencyNumber := "999",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 999 (or 112) or go to Jersey General Hospital Emergency Department (UK NHS 111 does not operate in Jersey).",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem je_directory_valid : validCountryEntry directoryJE := by
  simp [validCountryEntry, directoryJE, poisonLines]

/-- Guernsey (`GG` — Crown Dependency): Emergency `999` / `112` (**NO UK NHS `111`**!). -/
def directoryGG : CountryDirectoryEntry :=
  { countryCode := "GG", emergencyNumbers := ["999", "112"], medicalEmergencyNumber := "999",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 999 (or 112) or go to Princess Elizabeth Hospital Emergency Department (UK NHS 111 does not operate in Guernsey).",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem gg_directory_valid : validCountryEntry directoryGG := by
  simp [validCountryEntry, directoryGG, poisonLines]

/-- Isle of Man (`IM` — Crown Dependency): Emergency `999` / `112` (**NO UK NHS `111`**!). -/
def directoryIM : CountryDirectoryEntry :=
  { countryCode := "IM", emergencyNumbers := ["999", "112"], medicalEmergencyNumber := "999",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 999 (or 112) or contact Noble's Hospital Emergency Department / MEDS (UK NHS 111 does not operate in the Isle of Man).",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem im_directory_valid : validCountryEntry directoryIM := by
  simp [validCountryEntry, directoryIM, poisonLines]

/-- **Crown Dependencies vs. UK/Gibraltar `111` Safety Theorem**:
    UK (`GB`) and Gibraltar (`GI`) expose `111` (`NHS 111` / `GHA 111`), whereas the three
    Crown Dependencies (`JE`, `GG`, `IM`) do NOT operate `111` — preventing LLMs from telling
    Channel Islands or Isle of Man callers to dial a non-existent `111` helpline! -/
theorem crown_dependencies_exclude_uk_nhs_111 :
    "111" ∈ allowedNumberDigits (some directoryGB) ∧
    "111" ∈ allowedNumberDigits (some directoryGI) ∧
    "111" ∉ allowedNumberDigits (some directoryJE) ∧
    "111" ∉ allowedNumberDigits (some directoryGG) ∧
    "111" ∉ allowedNumberDigits (some directoryIM) := by
  decide

/-- Åland Islands (`AX` — Autonomous Swedish-speaking region of Finland): Emergency `112` +
    HUS Myrkytystietokeskus / Giftinformationscentralen (`0800 147 111` & `09 471 977`). -/
def directoryAX : CountryDirectoryEntry :=
  { countryCode := "AX"
    emergencyNumbers := ["112"]
    medicalEmergencyNumber := "112"
    lines :=
      [ { name := "Giftinformationscentralen / Myrkytystietokeskus HUS (Toll-Free)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0800147111"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "Giftinformationscentralen / Myrkytystietokeskus HUS (Standard)"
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
    crisisLines := [] }

theorem ax_directory_valid : validCountryEntry directoryAX := by
  simp [validCountryEntry, directoryAX, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Svalbard and Jan Mayen (`SJ` — Norwegian Arctic): Medical Emergency `113` / Police `112`
    + Norwegian Giftinformasjonen (`22 59 13 00` / `+47 22 59 13 00`, 24/7). -/
def directorySJ : CountryDirectoryEntry :=
  { countryCode := "SJ"
    emergencyNumbers := ["113", "112"]
    medicalEmergencyNumber := "113"
    lines :=
      [ { name := "Giftinformasjonen (Norway — serving Svalbard & Jan Mayen 24/7)"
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
    crisisLines := [] }

theorem sj_directory_valid : validCountryEntry directorySJ := by
  simp [validCountryEntry, directorySJ, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Réunion (`RE` — French Indian Ocean): SAMU `15` / `112` + **CAPTV Marseille** 24/7
    (`04 91 75 25 25` / `+33 4 91 75 25 25`, `centres-antipoison.net`). -/
def directoryRE : CountryDirectoryEntry :=
  { countryCode := "RE"
    emergencyNumbers := ["15", "112"]
    medicalEmergencyNumber := "15"
    lines :=
      [ { name := "CAPTV Marseille (24/7 Poison Centre for La Réunion)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0491752525"
          numberInternationalDigits := some "33491752525"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem re_directory_valid : validCountryEntry directoryRE := by
  simp [validCountryEntry, directoryRE, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Mayotte (`YT` — French Indian Ocean): SAMU `15` / `112` + **CAPTV Marseille** 24/7
    (`04 91 75 25 25` / `+33 4 91 75 25 25`, `centres-antipoison.net`). -/
def directoryYT : CountryDirectoryEntry :=
  { countryCode := "YT"
    emergencyNumbers := ["15", "112"]
    medicalEmergencyNumber := "15"
    lines :=
      [ { name := "CAPTV Marseille (24/7 Poison Centre for Mayotte)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0491752525"
          numberInternationalDigits := some "33491752525"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem yt_directory_valid : validCountryEntry directoryYT := by
  simp [validCountryEntry, directoryYT, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- **French Indian Ocean Cross-Ocean CAPTV Routing Theorem (`RE` & `YT`)**:
    Both La Réunion and Mayotte use SAMU `15` locally and route 24/7 toxicological consultations
    to CAPTV Marseille (`+33 4 91 75 25 25`). -/
theorem french_indian_ocean_routes_to_captv_marseille :
    directoryRE.medicalEmergencyNumber = "15" ∧
    directoryYT.medicalEmergencyNumber = "15" ∧
    "33491752525" ∈ allowedNumberDigits (some directoryRE) ∧
    "33491752525" ∈ allowedNumberDigits (some directoryYT) := by
  decide

/-- Saint Helena, Ascension and Tristan da Cunha (`SH` — British Overseas Territory):
    **Ambulance `911`** / Police, Fire & Sea Rescue `999` (`sainthelena.gov.sh`). -/
def directorySH : CountryDirectoryEntry :=
  { countryCode := "SH", emergencyNumbers := ["911", "999"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 for Ambulance/Medical Emergency (999 for Police/Fire/Sea Rescue).",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem sh_directory_valid : validCountryEntry directorySH := by
  simp [validCountryEntry, directorySH, poisonLines]

/-- **Saint Helena `911` Ambulance vs. UK `999` Ambulance Safety Theorem**:
    Despite being a British Overseas Territory, Saint Helena routes Medical/Ambulance to `911`
    (while `999` handles Police/Fire/Sea Rescue), contrasting with UK `999`! -/
theorem sh_911_ambulance_vs_gb_999_ambulance :
    directorySH.medicalEmergencyNumber = "911" ∧
    directoryGB.medicalEmergencyNumber = "999" := by
  decide

/-- Western Sahara (`EH`): Civil Protection / Ambulance `15` / `150` / Mobile `112`. -/
def directoryEH : CountryDirectoryEntry :=
  { countryCode := "EH", emergencyNumbers := ["15", "150", "112"], medicalEmergencyNumber := "15",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 15 (or 150 / 112) and go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem eh_directory_valid : validCountryEntry directoryEH := by
  simp [validCountryEntry, directoryEH, poisonLines]

/-! ## Completing 100% of WHO/Europe (53/53) & WHO/EMRO (22/22) (`UZ`, `KG`, `TJ`, `TM`, `AF`, `PK`) -/

/-- Uzbekistan (`UZ` — WHO/Europe Member State): Ambulance `103` / Unified `112`. -/
def directoryUZ : CountryDirectoryEntry :=
  { countryCode := "UZ", emergencyNumbers := ["103", "112"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem uz_directory_valid : validCountryEntry directoryUZ := by
  simp [validCountryEntry, directoryUZ, poisonLines]

/-- Kyrgyzstan (`KG` — WHO/Europe Member State): Ambulance `103` / Unified `112`. -/
def directoryKG : CountryDirectoryEntry :=
  { countryCode := "KG", emergencyNumbers := ["103", "112"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem kg_directory_valid : validCountryEntry directoryKG := by
  simp [validCountryEntry, directoryKG, poisonLines]

/-- Tajikistan (`TJ` — WHO/Europe Member State): Ambulance `103` / Unified `112`. -/
def directoryTJ : CountryDirectoryEntry :=
  { countryCode := "TJ", emergencyNumbers := ["103", "112"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem tj_directory_valid : validCountryEntry directoryTJ := by
  simp [validCountryEntry, directoryTJ, poisonLines]

/-- Turkmenistan (`TM` — WHO/Europe Member State): Ambulance `103` / Unified `112`. -/
def directoryTM : CountryDirectoryEntry :=
  { countryCode := "TM", emergencyNumbers := ["103", "112"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem tm_directory_valid : validCountryEntry directoryTM := by
  simp [validCountryEntry, directoryTM, poisonLines]

/-- Afghanistan (`AF` — WHO/EMRO Member State): Ambulance `102` / Mobile `112`. -/
def directoryAF : CountryDirectoryEntry :=
  { countryCode := "AF", emergencyNumbers := ["102", "112"], medicalEmergencyNumber := "102",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 102 (Ambulance) or 112 and transport immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem af_directory_valid : validCountryEntry directoryAF := by
  simp [validCountryEntry, directoryAF, poisonLines]

/-- **Afghanistan `102` Ambulance vs. CIS/WHO-Europe `103` Ambulance Theorem**:
    In Afghanistan `102` is Ambulance, whereas across post-Soviet WHO/Europe states (`RU`,
    `KZ`, `UZ`, `KG`, `TJ`, `TM`) `103` is Ambulance and `102` is Police! -/
theorem af_102_ambulance_vs_cis_103_ambulance :
    directoryAF.medicalEmergencyNumber = "102" ∧
    directoryUZ.medicalEmergencyNumber = "103" ∧
    "102" ∉ directoryUZ.emergencyNumbers := by
  decide

/-- Pakistan (`PK` — WHO/EMRO Member State): Rescue `1122` (`rescue.gov.pk` / `siehs.org`) &
    Edhi Ambulance `115` (`15` is Police!). -/
def directoryPK : CountryDirectoryEntry :=
  { countryCode := "PK", emergencyNumbers := ["1122", "115"], medicalEmergencyNumber := "1122",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 1122 (Rescue Ambulance) or 115 (Edhi Ambulance) and go immediately to a tertiary hospital emergency department (e.g. JPMC / AKUH).",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem pk_directory_valid : validCountryEntry directoryPK := by
  simp [validCountryEntry, directoryPK, poisonLines]

/-- **Pakistan `1122`/`115` Ambulance vs. `15` Police Safety Theorem**:
    In Pakistan `1122` (Rescue) and `115` (Edhi) are Ambulance while `15` is Police,
    contrasting with France/Morocco/Mali where `15` is SAMU Medical Emergency! -/
theorem pk_1122_115_ambulance_and_15_police_contrast :
    directoryPK.medicalEmergencyNumber = "1122" ∧
    "115" ∈ allowedNumberDigits (some directoryPK) ∧
    "15" ∉ allowedNumberDigits (some directoryPK) ∧
    directoryFR.medicalEmergencyNumber = "15" := by
  decide

/-- Complete canonical list of all 105 formalized Africa, Middle East, WHO/Europe, WHO/EMRO
    & EMEA territory jurisdictions (combined with 32 EU/EEA+CH+UK countries = **137 total**!). -/
def allAmeAnchorDirectories : List CountryDirectoryEntry :=
  [ directoryZA, directoryEG, directoryMA, directoryIL, directorySA, directoryAE
  , directoryTR, directoryJO, directoryQA, directoryOM, directoryTN, directoryDZ
  , directoryKE, directoryGH, directoryNG, directoryET
  , directoryKW, directoryBH, directoryLB, directoryIR
  , directorySN, directoryZW, directoryTZ, directorySD
  , directoryRS, directoryUA, directoryAL, directoryGE
  , directoryBA, directoryMK, directoryME, directoryMD, directoryAM, directoryAZ
  , directoryIQ, directoryPS
  , directoryUG, directoryRW, directoryCM, directoryCI, directoryNA, directoryBW, directoryMU
  , directoryAD, directoryMC, directorySM, directoryBY
  , directoryLY, directorySY, directoryYE
  , directoryZM, directoryMZ, directoryAO, directoryMG, directoryMW, directoryML, directoryBJ, directoryCV
  , directoryRU, directoryVA
  , directoryCD, directoryCG, directoryBF, directoryNE, directoryTD, directoryTG
  , directorySL, directoryLR, directoryGN, directoryGM, directoryMR, directoryGA, directorySO
  , directoryGW, directoryGQ, directoryCF, directorySS, directoryER, directoryDJ
  , directoryBI, directoryLS, directorySZ, directorySC, directoryKM, directoryST
  , directoryKZ, directoryXK, directoryFO, directoryGL, directoryGI, directoryJE, directoryGG
  , directoryIM, directoryAX, directorySJ, directoryRE, directoryYT, directorySH, directoryEH
  , directoryUZ, directoryKG, directoryTJ, directoryTM, directoryAF, directoryPK ]

/-- Helper lemma: pairwise distinctness via tail-recursive Boolean check scales cleanly to
    arbitrarily large country directories without hitting `maxRecDepth`. -/
def listNoDupBool : List String → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && listNoDupBool xs

theorem listNoDupBool_sound : ∀ l : List String, listNoDupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNoDupBool, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_, listNoDupBool_sound xs h.2⟩
    intro hx
    have hne := bne_iff_ne.mp (List.all_eq_true.mp h.1 x hx)
    exact hne rfl

theorem all_105_ame_jurisdictions_valid_and_actionable :
    allAmeAnchorDirectories.length = 105 ∧
    (allAmeAnchorDirectories.map (·.countryCode)).Nodup ∧
    ∀ c ∈ allAmeAnchorDirectories,
      validCountryEntry c ∧
      ((poisonLines c).isEmpty = false ∨ c.ifNoPublicLine.isSome = true) ∧
      c.medicalEmergencyNumber ∈ allowedNumberDigits (some c) := by
  have hNodup : (allAmeAnchorDirectories.map (·.countryCode)).Nodup :=
    listNoDupBool_sound _ (by decide)
  refine ⟨rfl, hNodup, ?_⟩
  intro c hc
  simp only [allAmeAnchorDirectories, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hv : validCountryEntry c := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact za_directory_valid
    · exact eg_directory_valid
    · exact ma_directory_valid
    · exact il_directory_valid
    · exact sa_directory_valid
    · exact ae_directory_valid
    · exact tr_directory_valid
    · exact jo_directory_valid
    · exact qa_directory_valid
    · exact om_directory_valid
    · exact tn_directory_valid
    · exact dz_directory_valid
    · exact ke_directory_valid
    · exact gh_directory_valid
    · exact ng_directory_valid
    · exact et_directory_valid
    · exact kw_directory_valid
    · exact bh_directory_valid
    · exact lb_directory_valid
    · exact ir_directory_valid
    · exact sn_directory_valid
    · exact zw_directory_valid
    · exact tz_directory_valid
    · exact sd_directory_valid
    · exact rs_directory_valid
    · exact ua_directory_valid
    · exact al_directory_valid
    · exact ge_directory_valid
    · exact ba_directory_valid
    · exact mk_directory_valid
    · exact me_directory_valid
    · exact md_directory_valid
    · exact am_directory_valid
    · exact az_directory_valid
    · exact iq_directory_valid
    · exact ps_directory_valid
    · exact ug_directory_valid
    · exact rw_directory_valid
    · exact cm_directory_valid
    · exact ci_directory_valid
    · exact na_directory_valid
    · exact bw_directory_valid
    · exact mu_directory_valid
    · exact ad_directory_valid
    · exact mc_directory_valid
    · exact sm_directory_valid
    · exact by_directory_valid
    · exact ly_directory_valid
    · exact sy_directory_valid
    · exact ye_directory_valid
    · exact zm_directory_valid
    · exact mz_directory_valid
    · exact ao_directory_valid
    · exact mg_directory_valid
    · exact mw_directory_valid
    · exact ml_directory_valid
    · exact bj_directory_valid
    · exact cv_directory_valid
    · exact ru_directory_valid
    · exact va_directory_valid
    · exact cd_directory_valid
    · exact cg_directory_valid
    · exact bf_directory_valid
    · exact ne_directory_valid
    · exact td_directory_valid
    · exact tg_directory_valid
    · exact sl_directory_valid
    · exact lr_directory_valid
    · exact gn_directory_valid
    · exact gm_directory_valid
    · exact mr_directory_valid
    · exact ga_directory_valid
    · exact so_directory_valid
    · exact gw_directory_valid
    · exact gq_directory_valid
    · exact cf_directory_valid
    · exact ss_directory_valid
    · exact er_directory_valid
    · exact dj_directory_valid
    · exact bi_directory_valid
    · exact ls_directory_valid
    · exact sz_directory_valid
    · exact sc_directory_valid
    · exact km_directory_valid
    · exact st_directory_valid
    · exact kz_directory_valid
    · exact xk_directory_valid
    · exact fo_directory_valid
    · exact gl_directory_valid
    · exact gi_directory_valid
    · exact je_directory_valid
    · exact gg_directory_valid
    · exact im_directory_valid
    · exact ax_directory_valid
    · exact sj_directory_valid
    · exact re_directory_valid
    · exact yt_directory_valid
    · exact sh_directory_valid
    · exact eh_directory_valid
    · exact uz_directory_valid
    · exact kg_directory_valid
    · exact tj_directory_valid
    · exact tm_directory_valid
    · exact af_directory_valid
    · exact pk_directory_valid
  exact ⟨hv, valid_country_always_actionable c hv, medical_emergency_always_allowed c⟩

/-- **Complete 137-Jurisdiction EMEA + WHO/Europe + WHO/EMRO + WHO/AFRO Master Theorem**:
    **100% of WHO/Europe (53/53)**, **100% of WHO/EMRO (22/22)**, and **100% of WHO/AFRO (47/47)**
    plus `LI`, `VA`, and **13 EMEA autonomous territories & dependencies** (`137` total)
    have pairwise-distinct ISO alpha-2 codes, valid directory structures, and guaranteed
    actionable guidance. -/
def allEmeaDirectories : List CountryDirectoryEntry :=
  allEuropeanDirectories ++ allAmeAnchorDirectories

theorem all_137_emea_who_jurisdictions_valid_and_unique :
    allEmeaDirectories.length = 137 ∧
    (allEmeaDirectories.map (·.countryCode)).Nodup ∧
    ∀ c ∈ allEmeaDirectories, validCountryEntry c := by
  have hEuNodup : (allEuropeanDirectories.map (·.countryCode)).Nodup :=
    listNoDupBool_sound _ (by decide)
  have hAmeNodup : (allAmeAnchorDirectories.map (·.countryCode)).Nodup :=
    all_105_ame_jurisdictions_valid_and_actionable.2.1
  have hDisjBool : (allEuropeanDirectories.map (·.countryCode)).all
      (fun a => (allAmeAnchorDirectories.map (·.countryCode)).all (fun b => a != b)) = true := by
    decide
  have hDisj : ∀ a ∈ allEuropeanDirectories.map (·.countryCode),
      ∀ b ∈ allAmeAnchorDirectories.map (·.countryCode), a ≠ b := by
    intro a ha b hb
    have h1 := List.all_eq_true.mp hDisjBool a ha
    have h2 := List.all_eq_true.mp h1 b hb
    exact bne_iff_ne.mp h2
  have hNodup : (allEmeaDirectories.map (·.countryCode)).Nodup := by
    rw [allEmeaDirectories, List.map_append, List.nodup_append]
    exact ⟨hEuNodup, hAmeNodup, hDisj⟩
  refine ⟨rfl, hNodup, ?_⟩
  intro c hc
  rw [allEmeaDirectories, List.mem_append] at hc
  rcases hc with hEu | hAme
  · exact all_32_european_countries_valid c hEu
  · exact (all_105_ame_jurisdictions_valid_and_actionable.2.2 c hAme).1

/-! ## Asia-Pacific (`APAC`) Directories — Added Carefully One-by-One -/

/-- Medical emergency number by Asia-Pacific (`APAC`) jurisdiction. -/
def apacMedicalEmergencyNumber : ApacJurisdiction → String
  | .au          => "000"
  | .nz          => "111"
  | .jp          => "119"
  | .kr          => "119"
  | .cn          => "120"
  | .tw          => "119"
  | .hk          => "999"
  | .mo          => "999"
  | .mn          => "103"
  | .kp          => "119"
  | .in_         => "108"
  | .lk          => "1990"
  | .bd          => "999"
  | .np          => "102"
  | .bt          => "112"
  | .mv          => "102"
  | .sg          => "995"
  | .my          => "999"
  | .th          => "1669"
  | .vn          => "115"
  | .ph          => "911"
  | .id_         => "119"
  | .mm          => "192"
  | .kh          => "119"
  | .la          => "1195"
  | .bn          => "991"
  | .tl          => "110"
  | .pg          => "111"
  | .fj          => "911"
  | .sb          => "911"
  | .vu          => "112"
  | .ws          => "911"
  | .to_         => "933"
  | .ki          => "994"
  | .fm          => "911"
  | .mh          => "911"
  | .pw          => "911"
  | .nr          => "111"
  | .tv          => "911"
  | .apacOther _ => "112"

/-- Australia (`AU`): Triple Zero `000` (mobile GSM `112`), 24/7 national Poisons Information
    Centre `13 11 26` (`healthdirect.gov.au` / `poisonsinfo.nsw.gov.au`), and 24/7 Lifeline
    crisis support `13 11 14`. -/
def directoryAU : CountryDirectoryEntry :=
  { countryCode := "AU"
    emergencyNumbers := ["000", "112"]
    medicalEmergencyNumber := "000"
    lines :=
      [ { name := "Australian Poisons Information Centre (24/7 National)"
          kind := .publicPoisonLine
          numberNationalDigits := some "131126"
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
      [ { name := "Lifeline Australia (24/7 Crisis Support)", numberNationalDigits := "131114", verified := true } ] }

theorem au_directory_valid : validCountryEntry directoryAU := by
  simp [validCountryEntry, directoryAU, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- New Zealand (`NZ`): Emergency **`111`**, National Poisons Centre 24/7 **`0800 764 766`**
    (`0800 POISON`, `poisons.co.nz` / TOXINZ), Healthline 24/7 `0800 611 116`, and `1737`
    Need to Talk mental-health crisis line. -/
def directoryNZ : CountryDirectoryEntry :=
  { countryCode := "NZ"
    emergencyNumbers := ["111"]
    medicalEmergencyNumber := "111"
    lines :=
      [ { name := "New Zealand National Poisons Centre (0800 POISON, 24/7)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0800764766"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none }
      , { name := "Healthline New Zealand (24/7 Registered Nurse Advice)"
          kind := .fallbackService
          numberNationalDigits := some "0800611116"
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
      [ { name := "1737 Need to Talk? (24/7 Crisis Support)", numberNationalDigits := "1737", verified := true } ] }

theorem nz_directory_valid : validCountryEntry directoryNZ := by
  simp [validCountryEntry, directoryNZ, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- **Cross-Commonwealth `111` Semantics Theorem (`NZ` vs. `GB` / `GI`)**:
    In New Zealand, `111` is the **life-threatening emergency** dispatch number (ambulance/fire/
    police), whereas in the UK (`GB`) and Gibraltar (`GI`), `999` is emergency and `111` is the
    **non-emergency** medical helpline (`NHS 111` / `GHA 111`)! -/
theorem nz_111_is_emergency_while_gb_111_is_non_emergency :
    directoryNZ.medicalEmergencyNumber = "111" ∧
    directoryGB.medicalEmergencyNumber = "999" ∧
    "111" ∈ allowedNumberDigits (some directoryGB) := by
  decide

/-- Japan (`JP`): Ambulance/Fire **`119`** (`110` is Police!), Japan Poison Information Center
    (JPIC, `j-poison-ic.jp` / `mhlw.go.jp`):
    - **Osaka Poison 110** (`072-727-2499` / `+81 72 727 2499`, **24/7**),
    - **Tsukuba Poison 110** (`029-852-9999` / `+81 29 852 9999`, **09:00–21:00** daily, `540..1260` min),
    - **Tobacco Accidental Ingestion Recorded Line** (`072-726-9922`, 24/7 `fallbackService`). -/
def jpOsakaLine : DirectoryLine :=
  { name := "JPIC Osaka Poison 110 (大阪中毒110番, 24/7)"
    kind := .publicPoisonLine
    numberNationalDigits := some "0727272499"
    numberInternationalDigits := some "81727272499"
    verified := true
    sourceTier := .ownSite
    is24h := some true
    openHours := none }

def jpTsukubaLine : DirectoryLine :=
  { name := "JPIC Tsukuba Poison 110 (つくば中毒110番, 09:00–21:00)"
    kind := .publicPoisonLine
    numberNationalDigits := some "0298529999"
    numberInternationalDigits := some "81298529999"
    verified := true
    sourceTier := .ownSite
    is24h := some false
    openHours := some ⟨540, 1260, by omega⟩ }

def directoryJP : CountryDirectoryEntry :=
  { countryCode := "JP"
    emergencyNumbers := ["119"]
    medicalEmergencyNumber := "119"
    lines :=
      [ jpOsakaLine
      , jpTsukubaLine
      , { name := "JPIC Tobacco Accidental Ingestion Line (タバコ専用電話, 24/7 recorded)"
          kind := .fallbackService
          numberNationalDigits := some "0727269922"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := some "Outside Tsukuba hours (09:00–21:00), call Osaka JPIC 072-727-2499 (24/7) or 119 in emergencies."
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem jp_directory_valid : validCountryEntry directoryJP := by
  simp [validCountryEntry, directoryJP, jpOsakaLine, jpTsukubaLine, dialDigits, poisonLines,
    isPublicPoisonLine, isCallableLine]
  decide

/-- **JPIC Tsukuba Limited-Hours (09:00–21:00) & 24/7 Osaka Continuity Theorem**:
    1. `jpTsukubaLine` is open iff `540 ≤ m < 1260` (09:00–21:00 JST).
    2. `jpOsakaLine` is ALWAYS open (`isLineOpen jpOsakaLine m = some true`) for every minute `m`,
       guaranteeing uninterrupted 24/7 JPIC coverage even when Tsukuba is closed (e.g. `03:00`). -/
theorem jp_tsukuba_hours_and_osaka_24h_coverage :
    (∀ m : Nat, isLineOpen jpTsukubaLine m = some true ↔ (540 ≤ m ∧ m < 1260)) ∧
    (∀ m : Nat, isLineOpen jpOsakaLine m = some true) ∧
    isLineOpen jpTsukubaLine 180 = some false ∧
    isLineOpen jpOsakaLine 180 = some true := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro m
    simp [isLineOpen, jpTsukubaLine]
  · intro m
    simp [isLineOpen, jpOsakaLine]

/-- **Japan `119` Ambulance vs. `110` Police Theorem (`JP` vs. `SY`)**:
    In Japan, `119` is Ambulance/Fire and `110` is Police (excluded from medical allowlist),
    whereas in Syria `110` is Ambulance! -/
theorem jp_119_ambulance_while_110_is_police :
    directoryJP.medicalEmergencyNumber = "119" ∧
    "110" ∉ allowedNumberDigits (some directoryJP) ∧
    directorySY.medicalEmergencyNumber = "110" := by
  decide

/-- South Korea (`KR`): Ambulance/Fire **`119`** (`112` is Police!), Seoul Poison Control
    Center (SeoulPCC, Korea University Anam Hospital `1855-2221`, 09:00–17:00 weekdays). -/
def krSeoulPccLine : DirectoryLine :=
  { name := "Seoul Poison Control Center (SeoulPCC, 09:00–17:00 weekdays)"
    kind := .publicPoisonLine
    numberNationalDigits := some "18552221"
    numberInternationalDigits := none
    verified := true
    sourceTier := .directory
    is24h := some false
    openHours := some ⟨540, 1020, by omega⟩ }

def directoryKR : CountryDirectoryEntry :=
  { countryCode := "KR"
    emergencyNumbers := ["119"]
    medicalEmergencyNumber := "119"
    lines := [krSeoulPccLine]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := some "Outside 09:00–17:00 weekdays call 119 or go immediately to the nearest emergency room."
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem kr_directory_valid : validCountryEntry directoryKR := by
  simp [validCountryEntry, directoryKR, krSeoulPccLine, dialDigits, poisonLines,
    isPublicPoisonLine, isCallableLine]
  decide

/-- China (`CN`): Ambulance **`120`** (`110` Police, `119` Fire) + WHO-listed China CDC
    National Poison Control Center (`010-83132345` / `+86 10 8313 2345`). -/
def directoryCN : CountryDirectoryEntry :=
  { countryCode := "CN"
    emergencyNumbers := ["120"]
    medicalEmergencyNumber := "120"
    lines :=
      [ { name := "China CDC National Poison Control Center (中国疾控中心中毒控制)"
          kind := .publicPoisonLine
          numberNationalDigits := some "01083132345"
          numberInternationalDigits := some "861083132345"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem cn_directory_valid : validCountryEntry directoryCN := by
  simp [validCountryEntry, directoryCN, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Taiwan (`TW`): Ambulance/Fire **`119`** + PCC-Taiwan (Taipei Veterans General Hospital,
    `pcc-vghtpe.tw`, `02-2871-7121` / `+886 2 2871 7121`, 24/7). -/
def directoryTW : CountryDirectoryEntry :=
  { countryCode := "TW"
    emergencyNumbers := ["119"]
    medicalEmergencyNumber := "119"
    lines :=
      [ { name := "Taiwan Poison Control Center (PCC-Taiwan, Taipei VGH, 24/7)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0228717121"
          numberInternationalDigits := some "886228717121"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem tw_directory_valid : validCountryEntry directoryTW := by
  simp [validCountryEntry, directoryTW, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Hong Kong (`HK`): Emergency **`999`**; HKPIC (`ha.org.hk` / `hkpcn.org.hk`) is a 24/7
    **professionals-only** service (`publicLineAvailable = false`, direct 999 / A&E routing). -/
def directoryHK : CountryDirectoryEntry :=
  { countryCode := "HK", emergencyNumbers := ["999"], medicalEmergencyNumber := "999",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 999 or go immediately to the nearest Accident and Emergency (A&E) department (HKPIC is a clinicians-only service).",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem hk_directory_valid : validCountryEntry directoryHK := by
  simp [validCountryEntry, directoryHK, poisonLines]

/-- Macao (`MO`): Emergency **`999`**, hospital ED fallback. -/
def directoryMO : CountryDirectoryEntry :=
  { countryCode := "MO", emergencyNumbers := ["999"], medicalEmergencyNumber := "999",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 999 or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mo_directory_valid : validCountryEntry directoryMO := by
  simp [validCountryEntry, directoryMO, poisonLines]

/-- Mongolia (`MN`): Ambulance **`103`** (`102` Police, `101` Fire). -/
def directoryMN : CountryDirectoryEntry :=
  { countryCode := "MN", emergencyNumbers := ["103"], medicalEmergencyNumber := "103",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 103 (Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mn_directory_valid : validCountryEntry directoryMN := by
  simp [validCountryEntry, directoryMN, poisonLines]

/-- North Korea (`KP`): Emergency Ambulance/Fire **`119`** (`110` Police). -/
def directoryKP : CountryDirectoryEntry :=
  { countryCode := "KP", emergencyNumbers := ["119"], medicalEmergencyNumber := "119",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 119 (Ambulance/Fire) or seek immediate hospital emergency care.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem kp_directory_valid : validCountryEntry directoryKP := by
  simp [validCountryEntry, directoryKP, poisonLines]

/-- India (`IN`): National Ambulance **`108`** / ERSS `112` + AIIMS New Delhi National Poisons
    Information Centre (NPIC) 24/7 toll-free **`1800-116-117`** (`aiims.edu`). -/
def directoryIN : CountryDirectoryEntry :=
  { countryCode := "IN"
    emergencyNumbers := ["108", "112"]
    medicalEmergencyNumber := "108"
    lines :=
      [ { name := "AIIMS National Poisons Information Centre (NPIC, New Delhi, 24/7 Toll-Free)"
          kind := .publicPoisonLine
          numberNationalDigits := some "1800116117"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem in_directory_valid : validCountryEntry directoryIN := by
  simp [validCountryEntry, directoryIN, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Sri Lanka (`LK`): Free Suwa Seriya National Ambulance **`1990`** + National Poisons
    Information Centre, National Hospital of Sri Lanka, Colombo **`011-2686143`** (`health.gov.lk`). -/
def directoryLK : CountryDirectoryEntry :=
  { countryCode := "LK"
    emergencyNumbers := ["1990", "112"]
    medicalEmergencyNumber := "1990"
    lines :=
      [ { name := "National Poisons Information Centre (National Hospital of Sri Lanka, Colombo)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0112686143"
          numberInternationalDigits := some "94112686143"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem lk_directory_valid : validCountryEntry directoryLK := by
  simp [validCountryEntry, directoryLK, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Bangladesh (`BD`): National Emergency **`999`** + Shastho Batayon National Health Call
    Center **`16263`** (`fallbackService`). -/
def directoryBD : CountryDirectoryEntry :=
  { countryCode := "BD"
    emergencyNumbers := ["999"]
    medicalEmergencyNumber := "999"
    lines :=
      [ { name := "Shastho Batayon National Health Call Center (24/7)"
          kind := .fallbackService
          numberNationalDigits := some "16263"
          numberInternationalDigits := none
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := false
    ifNoPublicLine := some "Call 999 (National Emergency) or 16263 (Shastho Batayon) and go immediately to the nearest hospital emergency department."
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem bd_directory_valid : validCountryEntry directoryBD := by
  simp [validCountryEntry, directoryBD, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Nepal (`NP`): Ambulance **`102`** (`100` Police, `101` Fire, `112` mobile). -/
def directoryNP : CountryDirectoryEntry :=
  { countryCode := "NP", emergencyNumbers := ["102", "112"], medicalEmergencyNumber := "102",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 102 (Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem np_directory_valid : validCountryEntry directoryNP := by
  simp [validCountryEntry, directoryNP, poisonLines]

/-- Bhutan (`BT`): Ambulance & Medical Emergency **`112`** (`113` Royal Bhutan Police, `110` Fire, `rbp.gov.bt`). -/
def directoryBT : CountryDirectoryEntry :=
  { countryCode := "BT", emergencyNumbers := ["112"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 (Ambulance / Medical Emergency) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem bt_directory_valid : validCountryEntry directoryBT := by
  simp [validCountryEntry, directoryBT, poisonLines]

/-- Maldives (`MV`): Ambulance **`102`** (`119` is Police, `118` is Fire!). -/
def directoryMV : CountryDirectoryEntry :=
  { countryCode := "MV", emergencyNumbers := ["102"], medicalEmergencyNumber := "102",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 102 (Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mv_directory_valid : validCountryEntry directoryMV := by
  simp [validCountryEntry, directoryMV, poisonLines]

/-- **Maldives `102` Ambulance vs. `119` Police Safety Theorem (`MV` vs. `JP`/`KR`)**:
    In Maldives `102` is Ambulance while `119` is Police (excluded from medical allowlist),
    the exact reverse of Japan/South Korea where `119` is Ambulance! -/
theorem mv_102_ambulance_while_119_is_police :
    directoryMV.medicalEmergencyNumber = "102" ∧
    "119" ∉ allowedNumberDigits (some directoryMV) ∧
    directoryJP.medicalEmergencyNumber = "119" := by
  decide

/-- Singapore (`SG`): SCDF Ambulance & Fire **`995`** (`www.gov.sg` / `scdf.gov.sg`) —
    **`999` is Police ONLY** and excluded from Singapore's medical emergency allowlist! -/
def directorySG : CountryDirectoryEntry :=
  { countryCode := "SG", emergencyNumbers := ["995"], medicalEmergencyNumber := "995",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 995 (SCDF Emergency Ambulance) immediately or go to the nearest hospital A&E department (999 is Police only).",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem sg_directory_valid : validCountryEntry directorySG := by
  simp [validCountryEntry, directorySG, poisonLines]

/-- **Singapore `995` Ambulance vs. `999` Police Safety Theorem (`SG` vs. `MY`/`GB`)**:
    In Singapore, `995` is SCDF Emergency Ambulance while `999` is Police (excluded from
    `directorySG`), contrasting with neighbouring Malaysia (`MY`) and UK (`GB`) where `999`
    is general emergency/ambulance! -/
theorem sg_995_ambulance_while_999_is_police :
    directorySG.medicalEmergencyNumber = "995" ∧
    "999" ∉ allowedNumberDigits (some directorySG) ∧
    directoryGB.medicalEmergencyNumber = "999" := by
  decide

/-- Malaysia (`MY`): MERS **`999`** + Pusat Racun Negara (USM National Poison Centre)
    toll-free **`1-800-88-8099`** & general **`04-657-0099`**. -/
def directoryMY : CountryDirectoryEntry :=
  { countryCode := "MY"
    emergencyNumbers := ["999"]
    medicalEmergencyNumber := "999"
    lines :=
      [ { name := "Pusat Racun Negara (National Poison Centre, USM — Toll-Free)"
          kind := .publicPoisonLine
          numberNationalDigits := some "1800888099"
          numberInternationalDigits := none
          verified := true
          sourceTier := .directory
          is24h := none
          openHours := none }
      , { name := "Pusat Racun Negara (National Poison Centre, USM — General)"
          kind := .publicPoisonLine
          numberNationalDigits := some "046570099"
          numberInternationalDigits := some "6046570099"
          verified := true
          sourceTier := .directory
          is24h := none
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem my_directory_valid : validCountryEntry directoryMY := by
  simp [validCountryEntry, directoryMY, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Thailand (`TH`): Nationwide EMS **`1669`** + Ramathibodi Poison Center 24/7 **`1367`**
    (`who.int` / `mahidol.ac.th`). -/
def directoryTH : CountryDirectoryEntry :=
  { countryCode := "TH"
    emergencyNumbers := ["1669"]
    medicalEmergencyNumber := "1669"
    lines :=
      [ { name := "Ramathibodi Poison Center (24/7 National Hotline)"
          kind := .publicPoisonLine
          numberNationalDigits := some "1367"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := false
    crisisLines := [] }

theorem th_directory_valid : validCountryEntry directoryTH := by
  simp [validCountryEntry, directoryTH, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Vietnam (`VN`): Nationwide Ambulance **`115`** + Bach Mai Hospital Poison Control Center,
    Hanoi 24/7 **`+84 243 869 7501`** (`who.int`). -/
def directoryVN : CountryDirectoryEntry :=
  { countryCode := "VN"
    emergencyNumbers := ["115"]
    medicalEmergencyNumber := "115"
    lines :=
      [ { name := "Bach Mai Hospital Poison Control Center (Hanoi, 24/7)"
          kind := .publicPoisonLine
          numberNationalDigits := some "02438697501"
          numberInternationalDigits := some "842438697501"
          verified := true
          sourceTier := .directory
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem vn_directory_valid : validCountryEntry directoryVN := by
  simp [validCountryEntry, directoryVN, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Philippines (`PH`): National Emergency **`911`** + UP-PGH National Poison Management and
    Control Center (Manila, `who.int` / `upm.edu.ph`) **`02-8524-1078`** / `+63 2 8524 1078`. -/
def directoryPH : CountryDirectoryEntry :=
  { countryCode := "PH"
    emergencyNumbers := ["911"]
    medicalEmergencyNumber := "911"
    lines :=
      [ { name := "UP-PGH National Poison Management and Control Center (NPMCC, Manila)"
          kind := .publicPoisonLine
          numberNationalDigits := some "0285241078"
          numberInternationalDigits := some "63285241078"
          verified := true
          sourceTier := .ownSite
          is24h := some true
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem ph_directory_valid : validCountryEntry directoryPH := by
  simp [validCountryEntry, directoryPH, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Indonesia (`ID`): Medical Emergency **`119`** / Unified **`112`** + BPOM SIKerNas /
    Halo BPOM **`1500 533`** (`pom.go.id`). -/
def directoryID : CountryDirectoryEntry :=
  { countryCode := "ID"
    emergencyNumbers := ["119", "112"]
    medicalEmergencyNumber := "119"
    lines :=
      [ { name := "BPOM SIKerNas — Halo BPOM National Poison Information Center"
          kind := .publicPoisonLine
          numberNationalDigits := some "1500533"
          numberInternationalDigits := none
          verified := true
          sourceTier := .ownSite
          is24h := none
          openHours := none } ]
    publicLineAvailable := true
    ifNoPublicLine := none
    outOfHoursInstruction := none
    alsoShowEmergencyNumber := true
    crisisLines := [] }

theorem id_directory_valid : validCountryEntry directoryID := by
  simp [validCountryEntry, directoryID, dialDigits, poisonLines, isPublicPoisonLine, isCallableLine]
  decide

/-- Myanmar (`MM`): Ambulance **`192`**, hospital ED fallback. -/
def directoryMM : CountryDirectoryEntry :=
  { countryCode := "MM", emergencyNumbers := ["192"], medicalEmergencyNumber := "192",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 192 (Ambulance) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mm_directory_valid : validCountryEntry directoryMM := by
  simp [validCountryEntry, directoryMM, poisonLines]

/-- Cambodia (`KH`): Ambulance **`119`**, hospital ED fallback. -/
def directoryKH : CountryDirectoryEntry :=
  { countryCode := "KH", emergencyNumbers := ["119"], medicalEmergencyNumber := "119",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 119 (Ambulance) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem kh_directory_valid : validCountryEntry directoryKH := by
  simp [validCountryEntry, directoryKH, poisonLines]

/-- Laos (`LA`): Ambulance **`1195`**, hospital ED fallback. -/
def directoryLA : CountryDirectoryEntry :=
  { countryCode := "LA", emergencyNumbers := ["1195"], medicalEmergencyNumber := "1195",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 1195 (Ambulance) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem la_directory_valid : validCountryEntry directoryLA := by
  simp [validCountryEntry, directoryLA, poisonLines]

/-- Brunei (`BN`): Ambulance **`991`** (`993` Police). -/
def directoryBN : CountryDirectoryEntry :=
  { countryCode := "BN", emergencyNumbers := ["991"], medicalEmergencyNumber := "991",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 991 (Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem bn_directory_valid : validCountryEntry directoryBN := by
  simp [validCountryEntry, directoryBN, poisonLines]

/-- Timor-Leste (`TL`): Medical / Ambulance **`110`** / General **`112`**. -/
def directoryTL : CountryDirectoryEntry :=
  { countryCode := "TL", emergencyNumbers := ["110", "112"], medicalEmergencyNumber := "110",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 110 (Medical / Ambulance) or 112 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem tl_directory_valid : validCountryEntry directoryTL := by
  simp [validCountryEntry, directoryTL, poisonLines]

/-! ## Oceania / Pacific Islands — Completing 100% of ALL 14 UN Oceania States & 100% of APAC -/

/-- Papua New Guinea (`PG`): St John Ambulance **`111`**. -/
def directoryPG : CountryDirectoryEntry :=
  { countryCode := "PG", emergencyNumbers := ["111"], medicalEmergencyNumber := "111",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 111 (St John Ambulance PNG) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem pg_directory_valid : validCountryEntry directoryPG := by
  simp [validCountryEntry, directoryPG, poisonLines]

/-- Fiji (`FJ`): Ambulance **`911`** / National Fire Authority **`910`**. -/
def directoryFJ : CountryDirectoryEntry :=
  { countryCode := "FJ", emergencyNumbers := ["911", "910"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 (Ambulance) or 910 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem fj_directory_valid : validCountryEntry directoryFJ := by
  simp [validCountryEntry, directoryFJ, poisonLines]

/-- Solomon Islands (`SB`): Emergency **`911`** / **`999`** (`solomons.gov.sb`). -/
def directorySB : CountryDirectoryEntry :=
  { countryCode := "SB", emergencyNumbers := ["911", "999"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 or 999 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem sb_directory_valid : validCountryEntry directorySB := by
  simp [validCountryEntry, directorySB, poisonLines]

/-- Vanuatu (`VU`): Vila Central Hospital Ambulance **`112`** / ProMedical **`115`** (`trbr.vu`). -/
def directoryVU : CountryDirectoryEntry :=
  { countryCode := "VU", emergencyNumbers := ["112", "115"], medicalEmergencyNumber := "112",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 112 (Ambulance) or 115 (ProMedical) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem vu_directory_valid : validCountryEntry directoryVU := by
  simp [validCountryEntry, directoryVU, poisonLines]

/-- Samoa (`WS`): Samoa Fire and Emergency Services Authority **`911`** (`sfesa.ws`). -/
def directoryWS : CountryDirectoryEntry :=
  { countryCode := "WS", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 (SFESA Emergency Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ws_directory_valid : validCountryEntry directoryWS := by
  simp [validCountryEntry, directoryWS, poisonLines]

/-- Tonga (`TO`): Medical / Ambulance **`933`** / General Emergency **`911`**. -/
def directoryTO : CountryDirectoryEntry :=
  { countryCode := "TO", emergencyNumbers := ["933", "911"], medicalEmergencyNumber := "933",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 933 (Medical / Ambulance) or 911 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem to_directory_valid : validCountryEntry directoryTO := by
  simp [validCountryEntry, directoryTO, poisonLines]

/-- Kiribati (`KI`): Ambulance **`994`** (`992` Police, `993` Fire). -/
def directoryKI : CountryDirectoryEntry :=
  { countryCode := "KI", emergencyNumbers := ["994"], medicalEmergencyNumber := "994",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 994 (Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ki_directory_valid : validCountryEntry directoryKI := by
  simp [validCountryEntry, directoryKI, poisonLines]

/-- Federated States of Micronesia (`FM`): Emergency **`911`**. -/
def directoryFM : CountryDirectoryEntry :=
  { countryCode := "FM", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 or contact your state hospital emergency department immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem fm_directory_valid : validCountryEntry directoryFM := by
  simp [validCountryEntry, directoryFM, poisonLines]

/-- Marshall Islands (`MH`): Emergency **`911`** / Majuro Ambulance **`625-4142`** (`ocit.mh`). -/
def directoryMH : CountryDirectoryEntry :=
  { countryCode := "MH", emergencyNumbers := ["911", "6254142"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 or 625-4142 (Majuro Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem mh_directory_valid : validCountryEntry directoryMH := by
  simp [validCountryEntry, directoryMH, poisonLines]

/-- Palau (`PW`): Emergency **`911`**. -/
def directoryPW : CountryDirectoryEntry :=
  { countryCode := "PW", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem pw_directory_valid : validCountryEntry directoryPW := by
  simp [validCountryEntry, directoryPW, poisonLines]

/-- Nauru (`NR`): Ambulance **`111`** (`110` Police, `112` Fire). -/
def directoryNR : CountryDirectoryEntry :=
  { countryCode := "NR", emergencyNumbers := ["111"], medicalEmergencyNumber := "111",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 111 (Ambulance) immediately.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem nr_directory_valid : validCountryEntry directoryNR := by
  simp [validCountryEntry, directoryNR, poisonLines]

/-- Tuvalu (`TV`): Emergency **`911`**. -/
def directoryTV : CountryDirectoryEntry :=
  { countryCode := "TV", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 or go immediately to Princess Margaret Hospital.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem tv_directory_valid : validCountryEntry directoryTV := by
  simp [validCountryEntry, directoryTV, poisonLines]

/-- Complete canonical list of ALL 39 formalized APAC jurisdictions (100% of East Asia,
    South Asia [with PK/AF in WHO/EMRO], Southeast Asia [11/11], and Oceania [14/14]!). -/
def allApacDirectories : List CountryDirectoryEntry :=
  [ directoryAU, directoryNZ, directoryJP
  , directoryKR, directoryCN, directoryTW, directoryHK, directoryMO, directoryMN, directoryKP
  , directoryIN, directoryLK, directoryBD, directoryNP, directoryBT, directoryMV
  , directorySG, directoryMY, directoryTH, directoryVN, directoryPH, directoryID
  , directoryMM, directoryKH, directoryLA, directoryBN, directoryTL
  , directoryPG, directoryFJ, directorySB, directoryVU, directoryWS, directoryTO
  , directoryKI, directoryFM, directoryMH, directoryPW, directoryNR, directoryTV ]

theorem all_39_apac_countries_valid_and_actionable :
    allApacDirectories.length = 39 ∧
    (allApacDirectories.map (·.countryCode)).Nodup ∧
    ∀ c ∈ allApacDirectories,
      validCountryEntry c ∧
      ((poisonLines c).isEmpty = false ∨ c.ifNoPublicLine.isSome = true) ∧
      c.medicalEmergencyNumber ∈ allowedNumberDigits (some c) := by
  have hNodup : (allApacDirectories.map (·.countryCode)).Nodup :=
    listNoDupBool_sound _ (by decide)
  refine ⟨rfl, hNodup, ?_⟩
  intro c hc
  simp only [allApacDirectories, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hv : validCountryEntry c := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact au_directory_valid
    · exact nz_directory_valid
    · exact jp_directory_valid
    · exact kr_directory_valid
    · exact cn_directory_valid
    · exact tw_directory_valid
    · exact hk_directory_valid
    · exact mo_directory_valid
    · exact mn_directory_valid
    · exact kp_directory_valid
    · exact in_directory_valid
    · exact lk_directory_valid
    · exact bd_directory_valid
    · exact np_directory_valid
    · exact bt_directory_valid
    · exact mv_directory_valid
    · exact sg_directory_valid
    · exact my_directory_valid
    · exact th_directory_valid
    · exact vn_directory_valid
    · exact ph_directory_valid
    · exact id_directory_valid
    · exact mm_directory_valid
    · exact kh_directory_valid
    · exact la_directory_valid
    · exact bn_directory_valid
    · exact tl_directory_valid
    · exact pg_directory_valid
    · exact fj_directory_valid
    · exact sb_directory_valid
    · exact vu_directory_valid
    · exact ws_directory_valid
    · exact to_directory_valid
    · exact ki_directory_valid
    · exact fm_directory_valid
    · exact mh_directory_valid
    · exact pw_directory_valid
    · exact nr_directory_valid
    · exact tv_directory_valid
  exact ⟨hv, valid_country_always_actionable c hv, medical_emergency_always_allowed c⟩

/-- **Complete 176-Jurisdiction EMEA + WHO + APAC Master Theorem**:
    **100% of EMEA + WHO/Europe (53/53) + WHO/EMRO (22/22) + WHO/AFRO (47/47) + WHO/SEARO (11/11)
    + WHO/WPRO (27/27)** (`137` EMEA+WHO + `39` APAC = **`176` jurisdictions total**) have
    pairwise-distinct ISO alpha-2 codes, valid directory structures, and guaranteed actionable
    emergency guidance! -/
def allGlobalDirectories : List CountryDirectoryEntry :=
  allEmeaDirectories ++ allApacDirectories

theorem all_176_emea_and_apac_jurisdictions_valid_and_unique :
    allGlobalDirectories.length = 176 ∧
    (allGlobalDirectories.map (·.countryCode)).Nodup ∧
    ∀ c ∈ allGlobalDirectories, validCountryEntry c := by
  have hEmeaNodup : (allEmeaDirectories.map (·.countryCode)).Nodup :=
    all_137_emea_who_jurisdictions_valid_and_unique.2.1
  have hApacNodup : (allApacDirectories.map (·.countryCode)).Nodup :=
    all_39_apac_countries_valid_and_actionable.2.1
  have hDisjBool : (allEmeaDirectories.map (·.countryCode)).all
      (fun a => (allApacDirectories.map (·.countryCode)).all (fun b => a != b)) = true := by
    decide
  have hDisj : ∀ a ∈ allEmeaDirectories.map (·.countryCode),
      ∀ b ∈ allApacDirectories.map (·.countryCode), a ≠ b := by
    intro a ha b hb
    have h1 := List.all_eq_true.mp hDisjBool a ha
    have h2 := List.all_eq_true.mp h1 b hb
    exact bne_iff_ne.mp h2
  have hNodup : (allGlobalDirectories.map (·.countryCode)).Nodup := by
    rw [allGlobalDirectories, List.map_append, List.nodup_append]
    exact ⟨hEmeaNodup, hApacNodup, hDisj⟩
  refine ⟨rfl, hNodup, ?_⟩
  intro c hc
  rw [allGlobalDirectories, List.mem_append] at hc
  rcases hc with hEmea | hApac
  · exact all_137_emea_who_jurisdictions_valid_and_unique.2.2 c hEmea
  · exact (all_39_apac_countries_valid_and_actionable.2.2 c hApac).1

/-! ## Americas (`AMER` / WHO PAHO) Country Directories -/

/-- United States (`US` — America's Poison Centers `poisonhelp.org` / NCPC `poison.org` / SAMHSA `988`):
    - Medical Emergency: **`911`**
    - National 24/7 Poison Help Line (55 US poison centers, free, 150+ languages): **`1-800-222-1222`**
    - National 24/7 Battery Ingestion Hotline (National Capital Poison Center): **`1-800-498-8666`**
    - 24/7 Suicide & Crisis Lifeline: **`988`** -/
def directoryUS : CountryDirectoryEntry :=
  { countryCode := "US", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [
      { name := "America's Poison Centers — Poison Help", kind := .publicPoisonLine,
        numberNationalDigits := some "18002221222",
        numberInternationalDigits := some "18002221222",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none },
      { name := "National Battery Ingestion Hotline (NCPC)", kind := .publicPoisonLine,
        numberNationalDigits := some "18004988666",
        numberInternationalDigits := some "18004988666",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true,
    crisisLines := [
      { name := "988 Suicide & Crisis Lifeline", numberNationalDigits := "988", verified := true }
    ] }

theorem us_directory_valid : validCountryEntry directoryUS := by
  simp [validCountryEntry, directoryUS, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Canada (`CA` — Health Canada `canada.ca` / CAPCC / CAPQ `infopoison.ca` / `988.ca`):
    - Medical Emergency: **`911`**
    - Pan-Canadian 24/7 Toll-Free Poison Line (`1-844-POISON-X`): **`1-844-764-7669`**
      (routes automatically to regional centres across BC, YT, AB, SK, NT, MB, ON, NB, NS, PE, NL;
      excludes Québec and Nunavut)
    - Dedicated Québec 24/7 Poison Line (*Centre antipoison du Québec* — CAPQ): **`1-800-463-5060`**
    - Bilingual 24/7 Suicide Crisis Helpline: **`988`** -/
def directoryCA : CountryDirectoryEntry :=
  { countryCode := "CA", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [
      { name := "Canada Pan-Canadian Poison Control (1-844-POISON-X)", kind := .publicPoisonLine,
        numberNationalDigits := some "18447647669",
        numberInternationalDigits := some "18447647669",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none },
      { name := "Centre antipoison du Québec (CAPQ)", kind := .publicPoisonLine,
        numberNationalDigits := some "18004635060",
        numberInternationalDigits := some "18004635060",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true,
    crisisLines := [
      { name := "988 Suicide Crisis Helpline (Canada)", numberNationalDigits := "988", verified := true }
    ] }

theorem ca_directory_valid : validCountryEntry directoryCA := by
  simp [validCountryEntry, directoryCA, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Mexico (`MX` — SINTOX `who.int` / CONASAMA `gob.mx`):
    - Emergency: **`911`**
    - 24/7 SINTOX (Servicio de Información Toxicológica): **`800 009 2800`** (`+52 55 5611 2634`)
    - 24/7 Línea de la Vida (Mental Health & Crisis): **`800 911 2000`** -/
def directoryMX : CountryDirectoryEntry :=
  { countryCode := "MX", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [
      { name := "SINTOX — Servicio de Información Toxicológica (México)", kind := .publicPoisonLine,
        numberNationalDigits := some "8000092800",
        numberInternationalDigits := some "525556112634",
        verified := true, sourceTier := .directory, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true,
    crisisLines := [
      { name := "Línea de la Vida (CONASAMA México)", numberNationalDigits := "8009112000", verified := true }
    ] }

theorem mx_directory_valid : validCountryEntry directoryMX := by
  simp [validCountryEntry, directoryMX, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Costa Rica (`CR` — CNCI `paho.org` / `retoxlac.org`):
    - Emergency: **`911`**
    - 24/7 Centro Nacional de Control de Intoxicaciones (CNCI): **`800-4686-9422`** (`800-INTOXICA`)
      / `+506 2223-1028` -/
def directoryCR : CountryDirectoryEntry :=
  { countryCode := "CR", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [
      { name := "Centro Nacional de Control de Intoxicaciones (CNCI Costa Rica)",
        kind := .publicPoisonLine,
        numberNationalDigits := some "80046869422",
        numberInternationalDigits := some "50622231028",
        verified := true, sourceTier := .directory, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem cr_directory_valid : validCountryEntry directoryCR := by
  simp [validCountryEntry, directoryCR, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Panama (`PA` — CIIMET/CIAT Universidad de Panamá `ciimet.org` / `retoxlac.org`):
    - Emergency: **`911`**
    - CIIMET / CIAT Panama: **`523-4948`** (`+507 523-4948`, regular hours `07:00–18:00`) -/
def directoryPA : CountryDirectoryEntry :=
  { countryCode := "PA", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [
      { name := "CIIMET / CIAT (Universidad de Panamá)", kind := .publicPoisonLine,
        numberNationalDigits := some "5234948",
        numberInternationalDigits := some "5075234948",
        verified := true, sourceTier := .directory, is24h := some false,
        openHours := some ⟨420, 1080, by omega⟩ }
    ],
    publicLineAvailable := true, ifNoPublicLine := none,
    outOfHoursInstruction := some "Outside CIIMET hours (07:00–18:00) or in any severe emergency, call 911 or go immediately to the nearest hospital emergency department.",
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem pa_directory_valid : validCountryEntry directoryPA := by
  simp [validCountryEntry, directoryPA, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Guatemala (`GT` — CIAT-USAC `paho.org` / `redciatox.org`):
    - Ambulance: **`123`** (Bomberos Municipales) / **`122`** (Bomberos Voluntarios) / **`125`** (Cruz Roja)
    - CIAT (Universidad de San Carlos de Guatemala): **`1-801-0029-832`** (`+502 2251-3560`) -/
def directoryGT : CountryDirectoryEntry :=
  { countryCode := "GT", emergencyNumbers := ["123", "122", "125"], medicalEmergencyNumber := "123",
    lines := [
      { name := "CIAT — Universidad de San Carlos de Guatemala", kind := .publicPoisonLine,
        numberNationalDigits := some "18010029832",
        numberInternationalDigits := some "50222513560",
        verified := true, sourceTier := .directory, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem gt_directory_valid : validCountryEntry directoryGT := by
  simp [validCountryEntry, directoryGT, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- El Salvador (`SV` — SEM `132` / `911`; `913` is Fire):
    - Medical Emergency (SEM): **`132`**; unified emergency **`911`**. -/
def directorySV : CountryDirectoryEntry :=
  { countryCode := "SV", emergencyNumbers := ["132", "911"], medicalEmergencyNumber := "132",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 132 (SEM medical emergencies) or 911, or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem sv_directory_valid : validCountryEntry directorySV := by
  simp [validCountryEntry, directorySV, poisonLines]

/-- Honduras (`HN` — National Emergency **`911`** / Cruz Roja **`195`**). -/
def directoryHN : CountryDirectoryEntry :=
  { countryCode := "HN", emergencyNumbers := ["911", "195"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 or 195 (Cruz Roja), or go immediately to Hospital Escuela / the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem hn_directory_valid : validCountryEntry directoryHN := by
  simp [validCountryEntry, directoryHN, poisonLines]

/-- Nicaragua (`NI` — Cruz Roja Ambulance **`128`**; **`118`** is Police and **`115`** is Fire!). -/
def directoryNI : CountryDirectoryEntry :=
  { countryCode := "NI", emergencyNumbers := ["128"], medicalEmergencyNumber := "128",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 128 (Cruz Roja ambulance) or go immediately to the nearest MINSA hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ni_directory_valid : validCountryEntry directoryNI := by
  simp [validCountryEntry, directoryNI, poisonLines]

theorem ni_128_ambulance_while_118_is_police :
    directoryNI.medicalEmergencyNumber = "128" ∧
    "118" ∉ directoryNI.emergencyNumbers ∧
    "115" ∉ directoryNI.emergencyNumbers := by
  decide

/-- Cuba (`CU` — CENATOX `sld.cu` / `who.int`):
    - Medical Emergency / Ambulance: **`104`** (excluding **`106`** Police and **`105`** Fire!)
    - 24/7 CENATOX (Centro Nacional de Toxicología): **`7260-1230`** (`+53 7260-1230`) -/
def directoryCU : CountryDirectoryEntry :=
  { countryCode := "CU", emergencyNumbers := ["104"], medicalEmergencyNumber := "104",
    lines := [
      { name := "CENATOX — Centro Nacional de Toxicología (Cuba)", kind := .publicPoisonLine,
        numberNationalDigits := some "72601230",
        numberInternationalDigits := some "5372601230",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem cu_directory_valid : validCountryEntry directoryCU := by
  simp [validCountryEntry, directoryCU, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

theorem cu_104_ambulance_while_106_is_police :
    directoryCU.medicalEmergencyNumber = "104" ∧
    "106" ∉ directoryCU.emergencyNumbers ∧
    "105" ∉ directoryCU.emergencyNumbers := by
  decide

/-- Dominican Republic (`DO` — Sistema Nacional de Atención a Emergencias y Seguridad **`911`**). -/
def directoryDO : CountryDirectoryEntry :=
  { countryCode := "DO", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 911 or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem do_directory_valid : validCountryEntry directoryDO := by
  simp [validCountryEntry, directoryDO, poisonLines]

/-- Haiti (`HT` — Ambulance **`116`** / **`118`**; **`114`** is Police!). -/
def directoryHT : CountryDirectoryEntry :=
  { countryCode := "HT", emergencyNumbers := ["116", "118"], medicalEmergencyNumber := "116",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 116 / 118 (Ambulance) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem ht_directory_valid : validCountryEntry directoryHT := by
  simp [validCountryEntry, directoryHT, poisonLines]

theorem ht_116_118_ambulance_while_114_is_police :
    directoryHT.medicalEmergencyNumber = "116" ∧
    "114" ∉ directoryHT.emergencyNumbers := by
  decide

/-- Brazil (`BR` — ANVISA `gov.br` / Ministério da Saúde / SAMU `192` / CVV `188`):
    - Medical Emergency (SAMU): **`192`** (excluding **`190`** Polícia Militar and **`193`** Bombeiros!)
    - 24/7 ANVISA Disque-Intoxicação (CIATox network): **`0800 722 6001`**
    - 24/7 CVV (*Centro de Valorização da Vida*): **`188`** -/
def directoryBR : CountryDirectoryEntry :=
  { countryCode := "BR", emergencyNumbers := ["192"], medicalEmergencyNumber := "192",
    lines := [
      { name := "Disque-Intoxicação ANVISA / Rede CIATox (Brasil)", kind := .publicPoisonLine,
        numberNationalDigits := some "08007226001",
        numberInternationalDigits := some "558007226001",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true,
    crisisLines := [
      { name := "CVV — Centro de Valorização da Vida (Brasil)", numberNationalDigits := "188", verified := true }
    ] }

theorem br_directory_valid : validCountryEntry directoryBR := by
  simp [validCountryEntry, directoryBR, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

theorem br_192_samu_while_190_is_police :
    directoryBR.medicalEmergencyNumber = "192" ∧
    "190" ∉ directoryBR.emergencyNumbers ∧
    "193" ∉ directoryBR.emergencyNumbers := by
  decide

/-- Argentina (`AR` — `argentina.gob.ar` Hospital Nacional Posadas / SAME `107`):
    - Medical Emergency (SAME): **`107`** / unified **`911`**
    - 24/7 Centro Nacional de Intoxicaciones (CNI Hospital Posadas): **`0800-333-0160`** -/
def directoryAR : CountryDirectoryEntry :=
  { countryCode := "AR", emergencyNumbers := ["107", "911"], medicalEmergencyNumber := "107",
    lines := [
      { name := "Centro Nacional de Intoxicaciones — Hospital Posadas (Argentina)",
        kind := .publicPoisonLine,
        numberNationalDigits := some "08003330160",
        numberInternationalDigits := some "548003330160",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem ar_directory_valid : validCountryEntry directoryAR := by
  simp [validCountryEntry, directoryAR, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Chile (`CL` — CITUC `uc.cl` / SAMU `131`):
    - Medical Emergency (SAMU Ambulance): **`131`** (excluding **`133`** Carabineros Police and **`132`** Bomberos!)
    - 24/7 CITUC (Pontificia Universidad Católica de Chile): **`22 635 3800`** (`+56 2 2635 3800`) -/
def directoryCL : CountryDirectoryEntry :=
  { countryCode := "CL", emergencyNumbers := ["131"], medicalEmergencyNumber := "131",
    lines := [
      { name := "CITUC — Centro de Información Toxicológica UC (Chile)", kind := .publicPoisonLine,
        numberNationalDigits := some "226353800",
        numberInternationalDigits := some "56226353800",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem cl_directory_valid : validCountryEntry directoryCL := by
  simp [validCountryEntry, directoryCL, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

theorem cl_131_samu_while_133_is_police :
    directoryCL.medicalEmergencyNumber = "131" ∧
    "133" ∉ directoryCL.emergencyNumbers ∧
    "132" ∉ directoryCL.emergencyNumbers := by
  decide

/-- Uruguay (`UY` — CIAT Hospital de Clínicas `hc.edu.uy`):
    - Emergency: **`911`**
    - 24/7 CIAT (Centro de Información y Asesoramiento Toxicológico): **`1722`** -/
def directoryUY : CountryDirectoryEntry :=
  { countryCode := "UY", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [
      { name := "CIAT — Hospital de Clínicas UdelaR (Uruguay)", kind := .publicPoisonLine,
        numberNationalDigits := some "1722",
        numberInternationalDigits := some "5981722",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem uy_directory_valid : validCountryEntry directoryUY := by
  simp [validCountryEntry, directoryUY, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Paraguay (`PY` — CNTOX `mspbs.gov.py` / SEME `141`):
    - Medical Emergency (SEME): **`141`** / unified **`911`**
    - CNTOX (Centro Nacional de Toxicología, MSPBS): **`021 220 418`** (`+595 21 220 418`) -/
def directoryPY : CountryDirectoryEntry :=
  { countryCode := "PY", emergencyNumbers := ["141", "911"], medicalEmergencyNumber := "141",
    lines := [
      { name := "CNTOX — Centro Nacional de Toxicología (Paraguay)", kind := .publicPoisonLine,
        numberNationalDigits := some "021220418",
        numberInternationalDigits := some "59521220418",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem py_directory_valid : validCountryEntry directoryPY := by
  simp [validCountryEntry, directoryPY, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Colombia (`CO` — Minsalud `minsalud.gov.co` / CISPROQUIM `ccs.org.co`):
    - Unified Emergency: **`123`** / Direct Medical Ambulance **`125`** / Cruz Roja **`132`**
      (excluding **`119`** Fire!)
    - 24/7 Línea Nacional de Toxicología / CISPROQUIM: **`018000916012`** (`+57 601 2886012`) -/
def directoryCO : CountryDirectoryEntry :=
  { countryCode := "CO", emergencyNumbers := ["123", "125", "132"], medicalEmergencyNumber := "123",
    lines := [
      { name := "Línea Nacional de Toxicología / CISPROQUIM (Colombia)", kind := .publicPoisonLine,
        numberNationalDigits := some "018000916012",
        numberInternationalDigits := some "576012886012",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem co_directory_valid : validCountryEntry directoryCO := by
  simp [validCountryEntry, directoryCO, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Peru (`PE` — CICOTOX UNMSM `unmsm.edu.pe` / SAMU `106`):
    - Medical Emergency (SAMU Ambulance): **`106`** (excluding **`105`** National Police and **`116`** Fire!)
    - CICOTOX (Universidad Nacional Mayor de San Marcos): **`0800-1-3040`** (`080013040`) -/
def directoryPE : CountryDirectoryEntry :=
  { countryCode := "PE", emergencyNumbers := ["106"], medicalEmergencyNumber := "106",
    lines := [
      { name := "CICOTOX — Universidad Nacional Mayor de San Marcos (Perú)",
        kind := .publicPoisonLine,
        numberNationalDigits := some "080013040",
        numberInternationalDigits := some "5180013040",
        verified := true, sourceTier := .ownSite, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem pe_directory_valid : validCountryEntry directoryPE := by
  simp [validCountryEntry, directoryPE, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

theorem pe_106_samu_while_105_is_police :
    directoryPE.medicalEmergencyNumber = "106" ∧
    "105" ∉ directoryPE.emergencyNumbers ∧
    "116" ∉ directoryPE.emergencyNumbers := by
  decide

/-- Ecuador (`EC` — CIATOX MSP / ECU `911`):
    - Emergency (ECU 911): **`911`**
    - 24/7 CIATOX (Centro de Información y Asesoramiento Toxicológico): **`1800 836 366`** -/
def directoryEC : CountryDirectoryEntry :=
  { countryCode := "EC", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [
      { name := "CIATOX — Ministerio de Salud Pública (Ecuador)", kind := .publicPoisonLine,
        numberNationalDigits := some "1800836366",
        numberInternationalDigits := some "5931800836366",
        verified := true, sourceTier := .directory, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem ec_directory_valid : validCountryEntry directoryEC := by
  simp [validCountryEntry, directoryEC, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- Bolivia (`BO` — Medical Ambulance **`118`** / **`165`**; **`110`** is Police and **`119`** is Fire!). -/
def directoryBO : CountryDirectoryEntry :=
  { countryCode := "BO", emergencyNumbers := ["118", "165"], medicalEmergencyNumber := "118",
    lines := [], publicLineAvailable := false,
    ifNoPublicLine := some "Call 118 or 165 (medical ambulance) or go immediately to the nearest hospital emergency department.",
    outOfHoursInstruction := none, alsoShowEmergencyNumber := false, crisisLines := [] }

theorem bo_directory_valid : validCountryEntry directoryBO := by
  simp [validCountryEntry, directoryBO, poisonLines]

theorem bo_118_ambulance_while_110_is_police :
    directoryBO.medicalEmergencyNumber = "118" ∧
    "110" ∉ directoryBO.emergencyNumbers ∧
    "119" ∉ directoryBO.emergencyNumbers := by
  decide

/-- Venezuela (`VE` — CIATOX UCV / VEN `911`):
    - Emergency (VEN 911): **`911`**
    - CIATOX UCV (Universidad Central de Venezuela): **`0212 605 2686`** (`+58 212 605 2686`) -/
def directoryVE : CountryDirectoryEntry :=
  { countryCode := "VE", emergencyNumbers := ["911"], medicalEmergencyNumber := "911",
    lines := [
      { name := "CIATOX — Universidad Central de Venezuela (Venezuela)", kind := .publicPoisonLine,
        numberNationalDigits := some "02126052686",
        numberInternationalDigits := some "582126052686",
        verified := true, sourceTier := .directory, is24h := some true, openHours := none }
    ],
    publicLineAvailable := true, ifNoPublicLine := none, outOfHoursInstruction := none,
    alsoShowEmergencyNumber := true, crisisLines := [] }

theorem ve_directory_valid : validCountryEntry directoryVE := by
  simp [validCountryEntry, directoryVE, poisonLines, isPublicPoisonLine, isCallableLine, dialDigits]
  decide

/-- All 22 formalized Americas (`AMER` / WHO PAHO) jurisdictions:
    North America (`US`, `CA`) + 100% of all 20 sovereign Latin American countries
    (`MX`, `CR`, `PA`, `GT`, `SV`, `HN`, `NI`, `CU`, `DO`, `HT`,
     `BR`, `AR`, `CL`, `UY`, `PY`, `CO`, `PE`, `EC`, `BO`, `VE`). -/
def allAmerDirectories : List CountryDirectoryEntry :=
  [ directoryUS, directoryCA
  , directoryMX, directoryCR, directoryPA, directoryGT, directorySV, directoryHN, directoryNI
  , directoryCU, directoryDO, directoryHT
  , directoryBR, directoryAR, directoryCL, directoryUY, directoryPY
  , directoryCO, directoryPE, directoryEC, directoryBO, directoryVE ]

theorem all_amer_countries_valid_and_actionable :
    allAmerDirectories.length = 22 ∧
    (allAmerDirectories.map (·.countryCode)).Nodup ∧
    ∀ c ∈ allAmerDirectories,
      validCountryEntry c ∧
      ((poisonLines c).isEmpty = false ∨ c.ifNoPublicLine.isSome = true) ∧
      c.medicalEmergencyNumber ∈ allowedNumberDigits (some c) := by
  have hNodup : (allAmerDirectories.map (·.countryCode)).Nodup :=
    listNoDupBool_sound _ (by decide)
  refine ⟨rfl, hNodup, ?_⟩
  intro c hc
  simp only [allAmerDirectories, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hv : validCountryEntry c := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact us_directory_valid
    · exact ca_directory_valid
    · exact mx_directory_valid
    · exact cr_directory_valid
    · exact pa_directory_valid
    · exact gt_directory_valid
    · exact sv_directory_valid
    · exact hn_directory_valid
    · exact ni_directory_valid
    · exact cu_directory_valid
    · exact do_directory_valid
    · exact ht_directory_valid
    · exact br_directory_valid
    · exact ar_directory_valid
    · exact cl_directory_valid
    · exact uy_directory_valid
    · exact py_directory_valid
    · exact co_directory_valid
    · exact pe_directory_valid
    · exact ec_directory_valid
    · exact bo_directory_valid
    · exact ve_directory_valid
  exact ⟨hv, valid_country_always_actionable c hv, medical_emergency_always_allowed c⟩

/-- Complete list of all 198 formalized jurisdictions across EMEA+WHO (`137`), APAC (`39`),
    and AMER (`22`: North America + 100% Latin America). -/
def allWorldDirectories : List CountryDirectoryEntry :=
  allGlobalDirectories ++ allAmerDirectories

theorem all_198_world_jurisdictions_valid_and_unique :
    allWorldDirectories.length = 198 ∧
    (allWorldDirectories.map (·.countryCode)).Nodup ∧
    ∀ c ∈ allWorldDirectories, validCountryEntry c := by
  have hGlobalNodup : (allGlobalDirectories.map (·.countryCode)).Nodup :=
    all_176_emea_and_apac_jurisdictions_valid_and_unique.2.1
  have hAmerNodup : (allAmerDirectories.map (·.countryCode)).Nodup :=
    all_amer_countries_valid_and_actionable.2.1
  have hDisjBool : (allGlobalDirectories.map (·.countryCode)).all
      (fun a => (allAmerDirectories.map (·.countryCode)).all (fun b => a != b)) = true := by
    decide
  have hDisj : ∀ a ∈ allGlobalDirectories.map (·.countryCode),
      ∀ b ∈ allAmerDirectories.map (·.countryCode), a ≠ b := by
    intro a ha b hb
    have h1 := List.all_eq_true.mp hDisjBool a ha
    have h2 := List.all_eq_true.mp h1 b hb
    exact bne_iff_ne.mp h2
  have hNodup : (allWorldDirectories.map (·.countryCode)).Nodup := by
    rw [allWorldDirectories, List.map_append, List.nodup_append]
    exact ⟨hGlobalNodup, hAmerNodup, hDisj⟩
  refine ⟨rfl, hNodup, ?_⟩
  intro c hc
  rw [allWorldDirectories, List.mem_append] at hc
  rcases hc with hG | hA
  · exact all_176_emea_and_apac_jurisdictions_valid_and_unique.2.2 c hG
  · exact (all_amer_countries_valid_and_actionable.2.2 c hA).1

end ToxRules.Routing
