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

/-!
# Polish Clinical Emergency Toxicology Rules (`PL` — PTTK / Ośrodki Toksykologii / Podyplomie / MZ)

Formalizes the clinical emergency toxicology rules used in Poland, sourced from:
- **Ośrodki Informacji Toksykologicznej** (`pctox.pl` — 4 verified 24/7 regional lines:
  Gdańsk, Kraków, Warszawa, Sosnowiec + 5 unverified entries excluded from `callableLines`),
  **`112`** (`alsoShowEmergencyNumber = true`), and **`116 123`** (`gov.pl`, 24/7).
- **Polskie Towarzystwo Toksykologii Klinicznej (PTTK)**, **Przegląd Pediatryczny**,
  **Podyplomie**, and **Termedia** clinical toxicology guidelines.

Modules formalized here:
1. **Polish Paracetamol Risk-Stratified Thresholds, Suicide Override & 3-Phase i.v. NAC**:
   - Standard acute toxic dose: `> 150 mg/kg` (or `> 10 g`).
   - High-risk patients (chronic alcohol, malnutrition/anorexia, CYP450 inducers, pre-existing
     liver/kidney disease): lowered absolute threshold **`6 g`** (matching Denmark's `6 g`!).
   - **Intentional / suicide attempt override**: ANY suicidal ingestion forces hospital /
     toxicology admission and verification regardless of declared dose!
   - Classic 3-phase i.v. NAC (`150 + 50 + 100 = 300 mg/kg`), golden window `8–10 h`,
     Rumack–Matthew valid `4–24 h`.
2. **Polish Adder Bite (*ukąszenie żmii zygzakowatej* — *Vipera berus*, Poland's sole
   native venomous snake; Podyplomie)**:
   - **EVERY bite requires hospital admission for `≥ 24 h` observation** (even with mild
     symptoms — provably stricter than France's `6 h` and Italy's `8 h` dry-bite minimums!).
   - Strict prohibitions: NO incisions (*nacinanie*), NO suction (*wysysanie*), NO
     cauterizing (*przypalanie*), NO tourniquet (*staza / opaska uciskowa*), and NO
     folk honey remedy; hospital physician-only antivenom (*surowica*).
3. **Death Cap (*muchomor sromotnikowy* — *Amanita phalloides*)**:
   - Thermostable amatoxins survive cooking, frying, and drying
     (`destroyedByCookingFryingOrDrying = false`); latency `6–24 h`; immediate toxicology
     ward admission; folk honey/milk/alcohol remedies strictly forbidden.
4. **Button Battery (*bateria guzikowa*) & 10-Country Comparison**:
   - Always `Urgency.emergency` (`112` / SOR; endoscopic removal `≤ 2 h`), NO emesis,
     honey strictly forbidden `< 12 m` (infant botulism) and NEVER for mushrooms/vipers.
   - Proves **`ten_country_button_battery_comparison`** (`PL`, `PT`, `ES`, `IT`, `FR`,
     `UK`, `DK`, `NO`, `FI` vs. `SE`).
5. **Activated Charcoal (*węgiel aktywny*)**:
   - `1 g/kg` (`50 g` adult), optimal `≤ 60 min` (up to `120 min`), contraindicated in
     impaired consciousness without endotracheal intubation, NEVER delays NAC.
6. **Polish Clause-Bounded Negation Safety (`wciaz` / `nadal` = "still")**:
   - 11th verified European language: proves `polish_wciaz_never_negates` and
     `polish_nadal_never_negates` (*"wciaz jest [nieprzytomny]"*, *"nadal ma [drgawki]"*
     stay `emergency`!).
-/

namespace ToxRules.Poland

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

/-! ## 1. Polish Paracetamol Thresholds, Suicide Override & 3-Phase i.v. NAC -/

def plParacetamolStandardPerKg : Q := mgPerKg 150
def plParacetamolStandardAbsKg : Q := grams 10
def plParacetamolHighRiskAbsKg : Q := grams 6     -- Alcoholism, malnutrition, CYP inducers, liver/kidney disease
def plNacLoadingPerKg          : Q := mgPerKg 150
def plNacMaint1PerKg           : Q := mgPerKg 50
def plNacMaint2PerKg           : Q := mgPerKg 100

structure PlParacetamolCase where
  dosePerKg : Q
  totalMassKg : Q
  hasHighRiskFactor : Bool      -- Chronic alcohol, malnutrition/anorexia, CYP450 inducers, liver/kidney disease
  isSuicideAttempt : Bool       -- Intentional self-harm: ALWAYS requires hospital toxicology verification
  unknownIngestionTime : Bool
  deriving Repr

/-- Exact Polish PTTK / Przegląd Pediatryczny paracetamol referral decision. -/
def plParacetamolRequiresHospital (c : PlParacetamolCase) : Bool :=
  let absLimit := if c.hasHighRiskFactor then plParacetamolHighRiskAbsKg else plParacetamolStandardAbsKg
  c.isSuicideAttempt || c.unknownIngestionTime ||
    decide (plParacetamolStandardPerKg < c.dosePerKg) ||
    decide (absLimit < c.totalMassKg)

/-- **Polish Paracetamol Safety & Suicide-Override Theorem**:
    1. Any suicide attempt (`isSuicideAttempt = true`) ALWAYS forces hospital toxicology
       verification regardless of declared dose.
    2. High-risk absolute threshold (`6 g`) is strictly stricter than standard (`10 g`)
       and equals Denmark's `6 g` adult threshold.
    3. 3-phase i.v. NAC (`150 + 50 + 100`) equals identically `300 mg/kg`. -/
theorem pl_paracetamol_safety_and_nac_exact (c : PlParacetamolCase) :
    (c.isSuicideAttempt = true → plParacetamolRequiresHospital c = true) ∧
    (c.unknownIngestionTime = true → plParacetamolRequiresHospital c = true) ∧
    plParacetamolHighRiskAbsKg < plParacetamolStandardAbsKg ∧
    Q.equiv plParacetamolHighRiskAbsKg dkParacetamolAdultAbsKg ∧
    Q.equiv (plNacLoadingPerKg + plNacMaint1PerKg + plNacMaint2PerKg) (mgPerKg 300) := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro h; simp [plParacetamolRequiresHospital, h]
  · intro h; simp [plParacetamolRequiresHospital, h]

/-! ## 2. Polish Adder Bite (*ukąszenie żmii zygzakowatej* — *Vipera berus*) -/

structure PlViperManagement where
  urgency : Urgency
  minHospitalObsHours : Nat           -- ALWAYS ≥ 24 h even for mild cases!
  immobilizeLimb : Bool
  forbidIncisionSuctionCauteryTourniquet : Bool
  forbidFolkHoneyRemedy : Bool
  physicianOnlyHospitalAntivenom : Bool
  deriving DecidableEq, Repr, BEq

def managePlViperBite (systemicSigns : Bool) : PlViperManagement :=
  { urgency := if systemicSigns then .emergency else .urgent
    minHospitalObsHours := 24
    immobilizeLimb := true
    forbidIncisionSuctionCauteryTourniquet := true
    forbidFolkHoneyRemedy := true
    physicianOnlyHospitalAntivenom := true }

/-- **Polish Viper-Bite 24 h Hospitalization Theorem & Cross-European Comparison (`PL` vs. `IT` vs. `FR`)**:
    In Poland, EVERY adder bite (*Vipera berus*) mandates at least `24 h` hospital observation
    (strictly longer than France's `6 h` and Italy's `8 h` Grade 0 minimums), with strict bans
    on incision, suction, cauterizing, tourniquets, and folk honey remedies. -/
theorem pl_viper_24h_obs_and_cross_european_ordering (sys : Bool) :
    Urgency.urgent ≤ (managePlViperBite sys).urgency ∧
    24 ≤ (managePlViperBite sys).minHospitalObsHours ∧
    (managePlViperBite sys).forbidIncisionSuctionCauteryTourniquet = true ∧
    (managePlViperBite sys).forbidFolkHoneyRemedy = true ∧
    (manageFrViperEnvenomation .grade0DryBite).minHospitalObsHours <
      (manageItViperEnvenomation .grade0DryBite).minHospitalObsHours ∧
    (manageItViperEnvenomation .grade0DryBite).minHospitalObsHours <
      (managePlViperBite sys).minHospitalObsHours := by
  cases sys <;> decide

/-! ## 3. Death Cap (*muchomor sromotnikowy* — *Amanita phalloides*) -/

structure PlDeathCapTriage where
  urgency : Urgency
  latencyMinHours : Nat                   -- 6 h
  latencyMaxHours : Nat                   -- 24 h
  destroyedByCookingFryingOrDrying : Bool -- ALWAYS false (thermostable amatoxins)
  forbidFolkHoneyMilkAlcohol : Bool       -- ALWAYS true
  immediateToxicologyWardAdmission : Bool
  deriving DecidableEq, Repr, BEq

def triagePlDeathCap (suspectedOrLongLatency : Bool) : PlDeathCapTriage :=
  { urgency := if suspectedOrLongLatency then .emergency else .urgent
    latencyMinHours := 6
    latencyMaxHours := 24
    destroyedByCookingFryingOrDrying := false
    forbidFolkHoneyMilkAlcohol := true
    immediateToxicologyWardAdmission := true }

theorem pl_death_cap_invariants (s : Bool) :
    (triagePlDeathCap s).destroyedByCookingFryingOrDrying = false ∧
    (triagePlDeathCap s).forbidFolkHoneyMilkAlcohol = true ∧
    (triagePlDeathCap s).immediateToxicologyWardAdmission = true ∧
    4 < (triagePlDeathCap s).latencyMinHours ∧
    Urgency.urgent ≤ (triagePlDeathCap s).urgency := by
  cases s <;> decide

/-! ## 4. Button Battery (*bateria guzikowa*) & 10-Country Comparison -/

structure PlButtonBatteryGuidance where
  urgency : Urgency
  endoscopicRemovalMaxHours : Nat  -- ≤ 2 h if lodged in oesophagus
  forbidEmesis : Bool
  allowHoneyUnderPhysicianGuidance : Bool
  delaySorForHoney : Bool
  deriving DecidableEq, Repr, BEq

def triagePlButtonBattery (inp : UkButtonBatteryInput) : PlButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours < 12) &&
    inp.fullyConsciousAbleToSwallowNoAirwayDistress &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    endoscopicRemovalMaxHours := 2
    forbidEmesis := true
    allowHoneyUnderPhysicianGuidance := honeyOk
    delaySorForHoney := false }

theorem pl_button_battery_always_112_and_infant_safe (inp : UkButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triagePlButtonBattery inp).urgency = .emergency ∧
    (triagePlButtonBattery inp).endoscopicRemovalMaxHours = 2 ∧
    (triagePlButtonBattery inp).forbidEmesis = true ∧
    (triagePlButtonBattery inp).delaySorForHoney = false ∧
    (triagePlButtonBattery inp).allowHoneyUnderPhysicianGuidance = false := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  exact ⟨rfl, rfl, rfl, rfl, by simp [triagePlButtonBattery, hnot]⟩

/-- **10-Country European Button-Battery Infant-Honey Theorem
    (`PL`, `PT`, `ES`, `IT`, `FR`, `UK`, `DK`, `NO`, `FI`, `SE`)**:
    For a 6-month-old infant 1 h post-ingestion with honey on hand, ALL 10 countries force
    `Urgency.emergency` with zero transport delay; 9 countries (`PL`, `PT`, `ES`, `IT`, `FR`,
    `UK`, `DK`, `NO`, `FI`) strictly forbid honey `< 12 m` (infant botulism), while Swedish
    regional guidance permits it. -/
theorem ten_country_button_battery_comparison :
    let esCase : EsButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        consciousAbleToSwallowNoDrooling := true, noHoneyAllergy := true,
        honeyImmediatelyAvailable := true }
    let ukToPlCase : UkButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        fullyConsciousAbleToSwallowNoAirwayDistress := true, honeyImmediatelyAvailable := true }
    let fiSeCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    let noDkCase : NoButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        suspectedEstablishedEsophagealInjury := false,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triagePlButtonBattery ukToPlCase).urgency = .emergency ∧
    (triagePlButtonBattery ukToPlCase).allowHoneyUnderPhysicianGuidance = false ∧
    (triagePtButtonBattery ukToPlCase).allowHoneyUnderDirectMedicalOrder = false ∧
    (triageEsButtonBattery esCase).allowPreHospitalHoney = false ∧
    (triageItButtonBattery ukToPlCase).allowHoneyEnRoute = false ∧
    (triageFrButtonBattery ukToPlCase).allowHoneyEnRoute = false ∧
    (triageUkButtonBattery ukToPlCase).allowHoneyEnRoute = false ∧
    (triageDkButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageNoButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageButtonBattery fiSeCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery fiSeCase).allowHoneyEnRoute = true := by
  decide

/-! ## 5. Activated Charcoal (*węgiel aktywny*) — Airway & No-NAC-Delay Invariant -/

structure PlCharcoalResult where
  contraindicated : Bool
  withinOptimalOneHour : Bool
  withinExtendedTwoHours : Bool
  delaysNacInitiation : Bool  -- ALWAYS false!
  deriving DecidableEq, Repr, BEq

def evaluatePlActivatedCharcoal (unconsciousOrImpairedNoIntubation : Bool)
    (timeSinceIngestionMin : Nat) : PlCharcoalResult :=
  { contraindicated := unconsciousOrImpairedNoIntubation
    withinOptimalOneHour := !unconsciousOrImpairedNoIntubation && decide (timeSinceIngestionMin ≤ 60)
    withinExtendedTwoHours := !unconsciousOrImpairedNoIntubation && decide (timeSinceIngestionMin ≤ 120)
    delaysNacInitiation := false }

theorem pl_charcoal_safety_invariants (unprot : Bool) (t : Nat) :
    (unprot = true → (evaluatePlActivatedCharcoal unprot t).contraindicated = true) ∧
    (evaluatePlActivatedCharcoal unprot t).delaysNacInitiation = false := by
  refine ⟨?_, rfl⟩
  intro h; simp [evaluatePlActivatedCharcoal, h]

/-! ## 6. Polish Clause-Bounded Negation Safety (`wciaz` / `nadal` = "still") -/

/-- Polish negators (normalized ASCII). Crucially, `"wciaz"` and `"nadal"` ("still")
    are NEVER negators! -/
def polishNegators : List String :=
  [ "nie", "nigdy", "zaden", "zadna", "zadne", "bez", "ani" ]

def checkPolishNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ polishNegators then some token else none
  else none

def polishNegatorInClause (prefixTokens : List String) : Option String :=
  match checkPolishNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkPolishNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkPolishNegatorAt prefixTokens 3

/-- Safety theorem: Polish `"wciaz"` ("still") NEVER negates a red flag. -/
theorem polish_wciaz_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ polishNegators) :
    polishNegatorInClause (xs ++ ["wciaz"]) = none := by
  have h1 : checkPolishNegatorAt (xs ++ ["wciaz"]) 1 = none := by
    unfold checkPolishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["wciaz"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["wciaz"])[(xs ++ ["wciaz"]).length - 1] = "wciaz" := by
      simp [List.getElem_append_right]
    have hnv : "wciaz" ∉ polishNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkPolishNegatorAt (xs ++ ["wciaz"]) d = none := by
    intro d hd
    unfold checkPolishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["wciaz"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["wciaz"])[(xs ++ ["wciaz"]).length - d] = xs[(xs ++ ["wciaz"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["wciaz"]).length - d] ∉ polishNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [polishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Safety theorem: Polish `"nadal"` ("still") NEVER negates a red flag. -/
theorem polish_nadal_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ polishNegators) :
    polishNegatorInClause (xs ++ ["nadal"]) = none := by
  have h1 : checkPolishNegatorAt (xs ++ ["nadal"]) 1 = none := by
    unfold checkPolishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["nadal"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["nadal"])[(xs ++ ["nadal"]).length - 1] = "nadal" := by
      simp [List.getElem_append_right]
    have hnv : "nadal" ∉ polishNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkPolishNegatorAt (xs ++ ["nadal"]) d = none := by
    intro d hd
    unfold checkPolishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["nadal"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["nadal"])[(xs ++ ["nadal"]).length - d] = xs[(xs ++ ["nadal"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["nadal"]).length - d] ∉ polishNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [polishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete Polish adversarial examples (11th European language verified!):
    - `"wciaz jest [nieprzytomny]"` ("is still unconscious") → NOT negated (stays emergency!)
    - `"nadal ma [drgawki]"` ("still has seizures") → NOT negated!
    - `"nie jest [nieprzytomny]"` ("is not unconscious") → negated by `"nie"` -/
theorem polish_negation_examples :
    polishNegatorInClause ["wciaz", "jest"] = none ∧
    polishNegatorInClause ["nadal", "ma"] = none ∧
    polishNegatorInClause ["nie", "jest"] = some "nie" := by
  decide

end ToxRules.Poland
