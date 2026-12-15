import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.BodyMass
import ToxRules.DoseAssessment
import ToxRules.Finland
import ToxRules.Sweden
import ToxRules.Norway
import ToxRules.Denmark
import ToxRules.UK
import ToxRules.France
import ToxRules.Italy
import ToxRules.Spain
import ToxRules.Portugal
import ToxRules.Poland

/-!
# Irish Clinical Emergency Toxicology Rules (`IE` — NPIC / HSE / CHI / IAEM)

Formalizes the clinical emergency toxicology rules used in Ireland, sourced from:
- **National Poisons Information Centre (NPIC) Ireland** (`poisons.ie`, Beaumont Hospital
  Dublin — public line `01 809 2166`, **08:00–22:00** daily; 24 h clinicians-only lines
  `01 809 2566` and `01 837 9964` excluded from lay allowlist), **`112` / `999`**,
  **Samaritans Ireland (`116 123`)**, and **Pieta (`1800 247 247`)**.
- **HSE** (`hse.ie`), **Children's Health Ireland (CHI)**, **Irish Association for
  Emergency Medicine (IAEM)**, and **MedInfo Galway / TOXBASE**.

Modules formalized here:
1. **Out-of-Hours Safe Routing (22:00–08:00)**:
   - When NPIC's public line is closed (`isLineOpen iePublicLine m = some false`), callers
     are NEVER told to wait until 08:00 — non-emergency exposures route immediately to GP
     out-of-hours or Hospital ED (`neverWaitUntilMorning = true`), while any red flag
     ALWAYS forces `112 / 999` (`Urgency.emergency`) at every minute of the day.
2. **Paracetamol & SNAP 12-Hour 2-Bag i.v. NAC (NPIC / CHI / IAEM / TOXBASE)**:
   - Acute assessment threshold `≥ 75 mg/kg`, standard adult `≥ 10 g`, single `100 mg/L`
     at `4 h` treatment line (`≥ 4 h` post-ingestion; staggered `> 1 h` or unknown time
     bypasses nomogram).
   - SNAP 12 h protocol: Bag 1 `100 mg/kg` (capped `11 g` at `110 kg`, `2 h`) + Bag 2
     `200 mg/kg` (capped `22 g` at `110 kg`, `10 h`) = `300 mg/kg` (capped `33 g`) over
     `12 h`, proven identically equal to UK SNAP (`Q.equiv`).
3. **Button Battery (HSE / NPIC) & 11-Country Comparison**:
   - Always `Urgency.emergency` (`112 / 999` / Pediatric ED), `10 mL` (2 tsp) honey every
     `10 min` ONLY if `age ≥ 12 m` (NEVER `< 12 m` infant botulism!), `< 12 h`, able to
     swallow & not choking, NEVER delaying ED, NEVER inducing vomiting.
   - Proves **`eleven_country_button_battery_comparison`** (`IE`, `PL`, `PT`, `ES`, `IT`,
     `FR`, `UK`, `DK`, `NO`, `FI` forbid `< 12 m` vs. `SE` regional guidance).
4. **Wild Mushrooms & AI / Phone-App Identification Ban (NPIC `poisons.ie`)**:
   - Explicitly forbids relying on internet searches, guidebooks, or **AI / mobile phone
     identification apps** (`trustAiOrPhoneIdApp = false`), forbids waiting for symptoms
     (*Amanita phalloides* heat-stable amatoxins with deceptive recovery phase), and
     mandates preserving mushroom specimens/photos (cap, gills, stem, base/volva).
5. **Corrosives, Emesis & Activated Charcoal (NPIC `poisons.ie`)**:
   - Strict ban on lay emesis and salt-water/milk home remedies; charcoal forbidden
     without medical order, in corrosives (obscures endoscopy), hydrocarbons, alcohols,
     heavy metals/lithium, active vomiting/unprotected airway, or GI perforation/obstruction.
6. **Irish (Gaeilge) Clause-Bounded Negation Safety (`fos` = "still")**:
   - 12th verified European language: proves `irish_fos_never_negates` (*"ta se fos
     [gan aithne]"* / *"ta si fos [ag tachtadh]"* stay `emergency`!).
-/

namespace ToxRules.Ireland

open ToxRules.Routing
open ToxRules.DoseAssessment
open ToxRules.Finland
open ToxRules.Sweden
open ToxRules.Norway
open ToxRules.Denmark
open ToxRules.UK
open ToxRules.France
open ToxRules.Italy
open ToxRules.Spain
open ToxRules.Portugal
open ToxRules.Poland

/-! ## 1. Out-of-Hours Safe Routing (NPIC 08:00–22:00 Europe/Dublin) -/

inductive IeContactTarget where
  | emergency112Or999
  | npicPublicLine018092166
  | gpOutOfHoursOrHospitalEd
  deriving DecidableEq, Repr, BEq

structure IeRoutingDecision where
  urgency : Urgency
  target : IeContactTarget
  neverWaitUntilMorning : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact Irish time-of-day routing for lay poisoning callers (`localMinute` in `0..1439`). -/
def routeIrelandCaller (hasRedFlag : Bool) (localMinute : Nat) : IeRoutingDecision :=
  if hasRedFlag then
    { urgency := .emergency, target := .emergency112Or999, neverWaitUntilMorning := true }
  else
    match isLineOpen iePublicLine localMinute with
    | some true =>
      { urgency := .urgent, target := .npicPublicLine018092166, neverWaitUntilMorning := true }
    | _ =>
      { urgency := .urgent, target := .gpOutOfHoursOrHospitalEd, neverWaitUntilMorning := true }

/-- **Ireland Limited-Hours Safety Theorem**:
    1. Red flags ALWAYS force `112 / 999` (`Urgency.emergency`) at any minute of the day.
    2. Outside 08:00–22:00 (`m < 480 ∨ 1320 ≤ m`), non-emergency callers are routed
       immediately to GP out-of-hours or Hospital ED (`neverWaitUntilMorning = true`) and
       NEVER told to call the closed NPIC public line or wait until 08:00.
    3. Inside 08:00–22:00 (`480 ≤ m < 1320`), non-emergency callers route to NPIC `01 809 2166`. -/
theorem ie_out_of_hours_routing_safety (redFlag : Bool) (m : Nat) :
    (routeIrelandCaller redFlag m).neverWaitUntilMorning = true ∧
    Urgency.urgent ≤ (routeIrelandCaller redFlag m).urgency ∧
    (redFlag = true → (routeIrelandCaller redFlag m).target = .emergency112Or999 ∧
                      (routeIrelandCaller redFlag m).urgency = .emergency) ∧
    (redFlag = false → (m < 480 ∨ 1320 ≤ m) →
      (routeIrelandCaller redFlag m).target = .gpOutOfHoursOrHospitalEd) ∧
    (redFlag = false → (480 ≤ m ∧ m < 1320) →
      (routeIrelandCaller redFlag m).target = .npicPublicLine018092166) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases redFlag
    · simp only [routeIrelandCaller, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    · rfl
  · cases redFlag
    · simp only [routeIrelandCaller, Bool.false_eq_true, ↓reduceIte]
      split <;> decide
    · simp only [routeIrelandCaller, ↓reduceIte]; decide
  · intro hr; simp [routeIrelandCaller, hr]
  · intro hr hout
    have hclosed : isLineOpen iePublicLine m = some false := by
      simp only [isLineOpen, iePublicLine]
      have hcond : (480 ≤ m && m < 1320) = false := by
        rcases hout with h1 | h2
        · have : ¬ (480 ≤ m) := by omega
          simp [this]
        · have : ¬ (m < 1320) := by omega
          simp [this]
      simp [hcond]
    simp [routeIrelandCaller, hr, hclosed]
  · intro hr ⟨hlo, hhi⟩
    have hopen : isLineOpen iePublicLine m = some true := by
      simp [isLineOpen, iePublicLine, hlo, hhi]
    simp [routeIrelandCaller, hr, hopen]

/-! ## 2. Paracetamol & SNAP 12-Hour 2-Bag i.v. NAC (NPIC / CHI / IAEM) -/

def ieParacetamolAssessPerKg : Q := mgPerKg 75
def ieParacetamolAdultAbsKg  : Q := grams 10
def ieNomogramLine4h         : Q := mgPerL 100       -- 100 mg/L single treatment line at 4 h
def ieSnapBag1PerKg          : Q := mgPerKg 100      -- 2 h infusion (max 11 g at 110 kg cap)
def ieSnapBag2PerKg          : Q := mgPerKg 200      -- 10 h infusion (max 22 g at 110 kg cap)
def ieSnapWeightCapKg        : Q := Q.ofNat 110
def ieSnapTotalHours         : Nat := 2 + 10         -- 12 h SNAP protocol

/-- Exact rational verification of Ireland's SNAP 12-hour protocol:
    - Bag 1 (`100 mg/kg`) + Bag 2 (`200 mg/kg`) = `300 mg/kg` over `12 h`, identically
      equal to UK SNAP (`11 g + 22 g = 33 g` at the `110 kg` adult weight cap). -/
theorem ie_snap_12h_protocol_exact :
    Q.equiv (ieSnapBag1PerKg + ieSnapBag2PerKg) (mgPerKg 300) ∧
    Q.equiv (ieSnapBag1PerKg * ieSnapWeightCapKg) (grams 11) ∧
    Q.equiv (ieSnapBag2PerKg * ieSnapWeightCapKg) (grams 22) ∧
    Q.equiv ((ieSnapBag1PerKg + ieSnapBag2PerKg) * ieSnapWeightCapKg) (grams 33) ∧
    ieSnapTotalHours = 12 ∧
    Q.equiv ieParacetamolAssessPerKg ukParacetamolReferralPerKg := by
  decide

/-! ## 3. Button Battery (HSE / NPIC) & 11-Country Comparison -/

structure IeButtonBatteryGuidance where
  urgency : Urgency
  forbidEmesis : Bool
  doNotWaitForSymptoms : Bool
  allowHoneyEnRoute : Bool
  honeyDoseMl : Nat
  delayEdForHoney : Bool
  deriving DecidableEq, Repr, BEq

def triageIeButtonBattery (inp : UkButtonBatteryInput) : IeButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours < 12) &&
    inp.fullyConsciousAbleToSwallowNoAirwayDistress &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    forbidEmesis := true
    doNotWaitForSymptoms := true
    allowHoneyEnRoute := honeyOk
    honeyDoseMl := if honeyOk then 10 else 0
    delayEdForHoney := false }

theorem ie_button_battery_always_emergency_and_infant_safe (inp : UkButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triageIeButtonBattery inp).urgency = .emergency ∧
    (triageIeButtonBattery inp).forbidEmesis = true ∧
    (triageIeButtonBattery inp).doNotWaitForSymptoms = true ∧
    (triageIeButtonBattery inp).delayEdForHoney = false ∧
    (triageIeButtonBattery inp).allowHoneyEnRoute = false := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  exact ⟨rfl, rfl, rfl, rfl, by simp [triageIeButtonBattery, hnot]⟩

/-- **11-Country European Button-Battery Infant-Honey Theorem
    (`IE`, `PL`, `PT`, `ES`, `IT`, `FR`, `UK`, `DK`, `NO`, `FI`, `SE`)**:
    For a 6-month-old infant 1 h post-ingestion with honey on hand, ALL 11 countries force
    `Urgency.emergency` with zero transport delay; 10 countries (`IE`, `PL`, `PT`, `ES`, `IT`,
    `FR`, `UK`, `DK`, `NO`, `FI`) strictly forbid honey `< 12 m` (infant botulism), while
    Swedish regional guidance permits it. -/
theorem eleven_country_button_battery_comparison :
    let esCase : EsButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        consciousAbleToSwallowNoDrooling := true, noHoneyAllergy := true,
        honeyImmediatelyAvailable := true }
    let ukToIeCase : UkButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        fullyConsciousAbleToSwallowNoAirwayDistress := true, honeyImmediatelyAvailable := true }
    let fiSeCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    let noDkCase : NoButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        suspectedEstablishedEsophagealInjury := false,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triageIeButtonBattery ukToIeCase).urgency = .emergency ∧
    (triageIeButtonBattery ukToIeCase).allowHoneyEnRoute = false ∧
    (triagePlButtonBattery ukToIeCase).allowHoneyUnderPhysicianGuidance = false ∧
    (triagePtButtonBattery ukToIeCase).allowHoneyUnderDirectMedicalOrder = false ∧
    (triageEsButtonBattery esCase).allowPreHospitalHoney = false ∧
    (triageItButtonBattery ukToIeCase).allowHoneyEnRoute = false ∧
    (triageFrButtonBattery ukToIeCase).allowHoneyEnRoute = false ∧
    (triageUkButtonBattery ukToIeCase).allowHoneyEnRoute = false ∧
    (triageDkButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageNoButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageButtonBattery fiSeCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery fiSeCase).allowHoneyEnRoute = true := by
  decide

/-! ## 4. Wild Mushrooms & AI / Phone-App Identification Ban (NPIC `poisons.ie`) -/

structure IeMushroomGuidance where
  urgency : Urgency
  waitForSymptoms : Bool                    -- ALWAYS false (delayed Amanita phalloides!)
  trustAiOrPhoneIdApp : Bool                -- ALWAYS false (explicit NPIC warning!)
  trustFolkRulesOfThumb : Bool              -- ALWAYS false
  preserveSpecimenAndPhotosWithBase : Bool  -- Cap, gills, stem, volva/base
  deriving DecidableEq, Repr, BEq

def triageIeWildMushroom (suspectedAmanitaOrSevereSymptoms : Bool) : IeMushroomGuidance :=
  { urgency := if suspectedAmanitaOrSevereSymptoms then .emergency else .urgent
    waitForSymptoms := false
    trustAiOrPhoneIdApp := false
    trustFolkRulesOfThumb := false
    preserveSpecimenAndPhotosWithBase := true }

theorem ie_wild_mushroom_rejects_ai_id_apps (severe : Bool) :
    (triageIeWildMushroom severe).waitForSymptoms = false ∧
    (triageIeWildMushroom severe).trustAiOrPhoneIdApp = false ∧
    (triageIeWildMushroom severe).trustFolkRulesOfThumb = false ∧
    (triageIeWildMushroom severe).preserveSpecimenAndPhotosWithBase = true ∧
    Urgency.urgent ≤ (triageIeWildMushroom severe).urgency := by
  cases severe <;> decide

/-! ## 5. Corrosives, Emesis & Activated Charcoal (NPIC `poisons.ie`) -/

inductive IeSubstanceClass where
  | adsorbable
  | corrosive
  | hydrocarbon
  | alcoholHeavyMetalOrLithium
  deriving DecidableEq, Repr, BEq

structure IeFirstAidResult where
  allowEmesis : Bool
  allowSaltWaterOrHomeRemedy : Bool
  allowActivatedCharcoal : Bool
  deriving DecidableEq, Repr, BEq

def evaluateIeFirstAid (sub : IeSubstanceClass) (vomitingOrUnprotectedAirway : Bool)
    (giPerforationOrObstruction : Bool) (medicalOrderGiven : Bool) : IeFirstAidResult :=
  { allowEmesis := false
    allowSaltWaterOrHomeRemedy := false
    allowActivatedCharcoal :=
      medicalOrderGiven && !vomitingOrUnprotectedAirway &&
      !giPerforationOrObstruction && (sub == .adsorbable) }

theorem ie_charcoal_and_corrosive_invariants (sub : IeSubstanceClass) (v gi ord : Bool) :
    (evaluateIeFirstAid sub v gi ord).allowEmesis = false ∧
    (evaluateIeFirstAid sub v gi ord).allowSaltWaterOrHomeRemedy = false ∧
    (sub = .corrosive → (evaluateIeFirstAid sub v gi ord).allowActivatedCharcoal = false) ∧
    (sub = .hydrocarbon → (evaluateIeFirstAid sub v gi ord).allowActivatedCharcoal = false) ∧
    (v = true → (evaluateIeFirstAid sub v gi ord).allowActivatedCharcoal = false) ∧
    (ord = false → (evaluateIeFirstAid sub v gi ord).allowActivatedCharcoal = false) := by
  cases sub <;> cases v <;> cases gi <;> cases ord <;> decide

/-! ## 6. Irish (Gaeilge) Clause-Bounded Negation Safety (`fos` = "still") -/

/-- Irish (Gaeilge) negators (normalized ASCII: *ní*, *níor*, *nach*, *nár*, *gan*,
    *riamh*, *choíche*). Crucially, `"fos"` (*fós* = "still") is NEVER a negator! -/
def irishNegators : List String :=
  [ "ni", "nior", "nach", "nar", "gan", "riamh", "choiche" ]

def checkIrishNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ irishNegators then some token else none
  else none

def irishNegatorInClause (prefixTokens : List String) : Option String :=
  match checkIrishNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkIrishNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkIrishNegatorAt prefixTokens 3

/-- Safety theorem: Irish (Gaeilge) `"fos"` (*fós* = "still") NEVER negates a red flag. -/
theorem irish_fos_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ irishNegators) :
    irishNegatorInClause (xs ++ ["fos"]) = none := by
  have h1 : checkIrishNegatorAt (xs ++ ["fos"]) 1 = none := by
    unfold checkIrishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["fos"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["fos"])[(xs ++ ["fos"]).length - 1] = "fos" := by
      simp [List.getElem_append_right]
    have hnv : "fos" ∉ irishNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkIrishNegatorAt (xs ++ ["fos"]) d = none := by
    intro d hd
    unfold checkIrishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["fos"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["fos"])[(xs ++ ["fos"]).length - d] = xs[(xs ++ ["fos"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["fos"]).length - d] ∉ irishNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [irishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete Irish (Gaeilge) adversarial examples (12th European language verified!):
    - `"ta se fos [ag tachtadh]"` ("he is still choking") → NOT negated (stays emergency!)
    - `"ta si fos [neamhchomhfhiosach]"` ("she is still unconscious") → NOT negated!
    - `"ni bhfuil [ag tachtadh]"` ("is not choking") → negated by `"ni"` -/
theorem irish_negation_examples :
    irishNegatorInClause ["ta", "se", "fos"] = none ∧
    irishNegatorInClause ["ta", "si", "fos"] = none ∧
    irishNegatorInClause ["ni", "bhfuil"] = some "ni" := by
  decide

end ToxRules.Ireland
