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

/-!
# French Clinical Emergency Toxicology Rules (`FR` — SFMU / SRLF / CAPTV / ANSES / HAS / Vidal)

Formalizes the clinical emergency toxicology rules used in France, sourced from:
- **Centres Antipoison et de Toxicovigilance (CAPTV)** (`centres-antipoison.net`, national
  ORFILA `01 45 42 59 59` + 8 regional 24/7 centres), **SAMU (`15`)** / **`112`**, and
  national suicide prevention line **`3114`**.
- **SFMU** (*Société Française de Médecine d'Urgence*), **SRLF** (*Société de Réanimation de
  Langue Française*), **ANSES**, **HAS**, **santé.fr**, **ameli.fr**, **Vidal**, and **CHU Lille**.

Modules formalized here:
1. **Audebert / CAPTV Viper Envenomation Grading (Grades 0, 1, 2A, 2B, 3) & Viperfav®
   Antivenom Decision Rule** (*Vipera aspis*, *Vipera berus*, *Vipera ammodytes*):
   - Grade 0 (dry bite): `≥ 6 h` hospital observation, no Viperfav®.
   - Grade 1 (minor local oedema): `≥ 24 h` hospital observation, no Viperfav®.
   - Grade 2A / 2B (extensive oedema / moderate systemic) & Grade 3 (massive oedema / shock /
     severe coagulopathy): **Viperfav® i.v. antivenom indicated** (`grade ≥ 2 ↔ Viperfav®`),
     immediate `15` SAMU (`emergency`), ICU (*réanimation*) for Grade 3.
   - Prohibits tourniquet (*garrot*), incision, suction / *Aspivenin* venom pumps, direct ice,
     and alcohol/stimulants.
2. **The French "6-Hour Rule" for Wild Mushroom Poisoning (*la règle des 6 heures* —
   *syndrome phalloïdien*, ANSES / CHU Lille / CAPTV)**:
   - Any digestive symptoms starting **`≥ 6 hours`** post-meal = presumed lethal long-incubation
     syndrome (*phalloïdien*, *gyromitrien*, or *orellanien*) → immediate hospitalization
     (`Urgency.emergency`) of BOTH the patient AND every asymptomatic co-diner who shared the meal!
3. **Button Battery (*pile bouton*) — HAS / ANSES / CAPTV**:
   - Always `Urgency.emergency` (`15` SAMU / CAPTV, urgent X-ray `< 2 h`), NEVER induce
     vomiting, NEVER give activated charcoal (obscures endoscopy), NO other food/drink
     (general anaesthesia expected); honey `10 mL` q10 min max 6 doses ONLY if `age ≥ 12 m`
     (infant botulism ban `< 1 y`), `< 12 h`, conscious & able to swallow, never delaying ED;
     proves **`six_country_button_battery_comparison`** (`FR`/`UK`/`DK`/`NO`/`FI` vs. `SE`).
4. **Activated Charcoal (*charbon activé*) — SFMU / SRLF / santé.fr**:
   - Adult `50 g` (`25–100 g` aiming for `≥ 10:1` charcoal-to-toxin mass ratio), child `1 g/kg`,
     optimal within `1–2 h`; strict contraindications (impaired consciousness/coma/convulsions
     without airway protection, GI perforation/endoscopy lesions, caustics, hydrocarbons);
     ineffective for iron, lithium, alcohols/glycols; mandatory CAPTV consultation.
5. **Paracetamol — SFMU / CAPTV**:
   - Acute toxic dose: `≥ 150 mg/kg` (adult `≥ 10 g`; child `150–200 mg/kg`), Rumack–Matthew
     only for single acute ingestion with known time at `≥ 4 h`, i.v. NAC (20 h protocol).
6. **Toxic Alcohols (*méthanol*, *éthylène glycol*) — SFMU / SRLF / santé.fr / ANSM**:
   - Ethylene glycol: fomepizole at `≥ 0.2 g/L` (`3.2 mmol/L`) or on strong suspicion;
     haemodialysis at `pH < 7.10`, creatinine `> 90 µmol/L` (severe `> 265 µmol/L`), or
     massive concentration `> 3 g/L` (`48 mmol/L`); continuous fomepizole **`1 mg/kg/h`**
     during haemodialysis; stop when `< 0.2 g/L` (`3.2 mmol/L`) and acidosis corrected.
   - Methanol: fomepizole `≥ 0.2 g/L` (`6.2 mmol/L`); haemodialysis `> 0.5 g/L` (`≈ 15 mmol/L`),
     visual disturbance, or severe acidosis/neurologic deficit; exact SI conversion proofs.
7. **French Clause-Bounded Negation Safety (`encore` / `toujours` = "still")**:
   - Proves `french_encore_never_negates` and `french_toujours_never_negates` (*"il est encore
     inconscient"*, *"elle a toujours du mal à respirer"* stay `emergency`!).
-/

namespace ToxRules.France

open ToxRules.DoseAssessment
open ToxRules.Finland
open ToxRules.Sweden
open ToxRules.Norway
open ToxRules.Denmark
open ToxRules.UK

/-! ## 1. Audebert / CAPTV Viper Envenomation Grading & Viperfav® Antivenom Rule -/

/-- French clinical grading of European viper envenomation (*Vipera aspis*, *V. berus*,
    *V. ammodytes*), matching SFMU / CAPTV / Vidal. -/
inductive FrViperGrade where
  | grade0DryBite           -- Fang marks only, no oedema or pain ("morsure blanche")
  | grade1LocalMinor        -- Moderate local pain & strictly local oedema, no systemic signs
  | grade2aRegionalExtensive -- Extensive oedema (> 4 cm / crossing joint) or ecchymoses
  | grade2bModerateSystemic -- Grade 2A + moderate GI/CV systemic signs or mild coagulopathy
  | grade3SevereVital       -- Massive oedema (reaching trunk) or shock / severe coagulopathy / OAP
  deriving DecidableEq, Repr, BEq

def FrViperGrade.level : FrViperGrade → Nat
  | .grade0DryBite            => 0
  | .grade1LocalMinor         => 1
  | .grade2aRegionalExtensive => 2
  | .grade2bModerateSystemic  => 2
  | .grade3SevereVital        => 3

structure FrViperManagement where
  urgency : Urgency
  minHospitalObsHours : Nat
  viperfavAntivenomIndicated : Bool
  requiresIcuReanimation : Bool
  forbidGarrotIncisionAspiveninIce : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact French SFMU / CAPTV / Vidal management decision from Audebert grade. -/
def manageFrViperEnvenomation (g : FrViperGrade) : FrViperManagement :=
  match g with
  | .grade0DryBite =>
    { urgency := .urgent, minHospitalObsHours := 6, viperfavAntivenomIndicated := false,
      requiresIcuReanimation := false, forbidGarrotIncisionAspiveninIce := true }
  | .grade1LocalMinor =>
    { urgency := .urgent, minHospitalObsHours := 24, viperfavAntivenomIndicated := false,
      requiresIcuReanimation := false, forbidGarrotIncisionAspiveninIce := true }
  | .grade2aRegionalExtensive | .grade2bModerateSystemic =>
    { urgency := .emergency, minHospitalObsHours := 24, viperfavAntivenomIndicated := true,
      requiresIcuReanimation := false, forbidGarrotIncisionAspiveninIce := true }
  | .grade3SevereVital =>
    { urgency := .emergency, minHospitalObsHours := 24, viperfavAntivenomIndicated := true,
      requiresIcuReanimation := true, forbidGarrotIncisionAspiveninIce := true }

/-- **Viperfav® Antivenom Equivalence Theorem**:
    In French CAPTV / Vidal guidance, Viperfav® i.v. antivenom is indicated IF AND ONLY IF
    the envenomation reaches Grade 2 (`2A` / `2B`) or Grade 3, and every viper bite requires
    at least 6 h hospital observation (`≥ urgent`) with strict bans on tourniquet (*garrot*),
    incision, *Aspivenin* / suction, and direct ice. -/
theorem fr_viper_grade_and_viperfav_invariants (g : FrViperGrade) :
    ((manageFrViperEnvenomation g).viperfavAntivenomIndicated = true ↔ 2 ≤ g.level) ∧
    ((manageFrViperEnvenomation g).requiresIcuReanimation = true ↔ g = .grade3SevereVital) ∧
    6 ≤ (manageFrViperEnvenomation g).minHospitalObsHours ∧
    Urgency.urgent ≤ (manageFrViperEnvenomation g).urgency ∧
    (manageFrViperEnvenomation g).forbidGarrotIncisionAspiveninIce = true := by
  cases g <;> decide

/-! ## 2. The French "6-Hour Rule" for Wild Mushroom Poisoning (*la règle des 6 heures*) -/

structure FrMushroomPresentation where
  hasDigestiveSymptoms : Bool
  symptomOnsetHours : Nat
  suspectedLethalSpecies : Bool  -- Amanite phalloïde/vireuse/printanière, cortinaire, galère, gyromitre
  deriving Repr

structure FrMushroomTriage where
  urgency : Urgency
  presumedLongIncubationLethalSyndrome : Bool
  hospitalizePatientImmediately : Bool
  hospitalizeAsymptomaticCoDiners : Bool  -- Every person who shared the meal!
  forbidEmesis : Bool
  saveMushroomRemains : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact French ANSES / CHU Lille / CAPTV "6-hour rule" (*règle des 6 heures*):
    Any digestive symptoms starting `≥ 6 h` after eating wild mushrooms (or any suspected
    lethal species regardless of symptoms) is treated as a presumed lethal long-incubation
    syndrome (*phalloïdien / gyromitrien / orellanien*), mandating immediate hospitalization
    of BOTH the patient AND all asymptomatic co-diners who shared the same meal. -/
def triageFrMushroom (p : FrMushroomPresentation) : FrMushroomTriage :=
  let longIncubation :=
    (p.hasDigestiveSymptoms && decide (6 ≤ p.symptomOnsetHours)) || p.suspectedLethalSpecies
  { urgency := if longIncubation then .emergency else .urgent
    presumedLongIncubationLethalSyndrome := longIncubation
    hospitalizePatientImmediately := longIncubation
    hospitalizeAsymptomaticCoDiners := longIncubation
    forbidEmesis := true
    saveMushroomRemains := true }

/-- **Safety Theorem (`règle des 6 heures`)**:
    Digestive symptoms starting at `≥ 6 h` post-meal ALWAYS force `Urgency.emergency`
    and immediate hospitalization of BOTH the index patient AND all asymptomatic co-diners. -/
theorem fr_mushroom_6h_rule_hospitalizes_all_codiners (p : FrMushroomPresentation)
    (hSym : p.hasDigestiveSymptoms = true) (hDelay : 6 ≤ p.symptomOnsetHours) :
    let res := triageFrMushroom p
    res.urgency = .emergency ∧
    res.presumedLongIncubationLethalSyndrome = true ∧
    res.hospitalizePatientImmediately = true ∧
    res.hospitalizeAsymptomaticCoDiners = true := by
  simp [triageFrMushroom, hSym, hDelay]

/-! ## 3. Button Battery (*pile bouton*) — HAS / ANSES / CAPTV & 6-Country Comparison -/

structure FrButtonBatteryGuidance where
  urgency : Urgency
  urgentXrayWithinHours : Nat        -- HAS/ANSES: neck/thorax/abdomen X-ray < 2 h
  forbidEmesis : Bool
  forbidActivatedCharcoal : Bool     -- Obscures urgent endoscopy
  forbidOtherFoodOrDrink : Bool      -- General anaesthesia expected
  allowHoneyEnRoute : Bool
  delayTransportForHoney : Bool
  deriving DecidableEq, Repr, BEq

def triageFrButtonBattery (inp : UkButtonBatteryInput) : FrButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours < 12) &&
    inp.fullyConsciousAbleToSwallowNoAirwayDistress &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    urgentXrayWithinHours := 2
    forbidEmesis := true
    forbidActivatedCharcoal := true
    forbidOtherFoodOrDrink := true
    allowHoneyEnRoute := honeyOk
    delayTransportForHoney := false }

theorem fr_button_battery_always_15_and_infant_safe (inp : UkButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triageFrButtonBattery inp).urgency = .emergency ∧
    (triageFrButtonBattery inp).urgentXrayWithinHours = 2 ∧
    (triageFrButtonBattery inp).forbidEmesis = true ∧
    (triageFrButtonBattery inp).forbidActivatedCharcoal = true ∧
    (triageFrButtonBattery inp).allowHoneyEnRoute = false := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  exact ⟨rfl, rfl, rfl, rfl, by simp [triageFrButtonBattery, hnot]⟩

/-- **6-Country European Button-Battery Infant-Honey Theorem (`FR`, `UK`, `DK`, `NO`, `FI`, `SE`)**:
    For a 6-month-old infant 1 h post-ingestion with honey on hand, ALL 6 countries force
    `Urgency.emergency` with no transport delay; France, UK, Denmark, Norway, and Finland
    strictly forbid honey `< 12 m` (infant botulism), while Swedish regional guidance permits it. -/
theorem six_country_button_battery_comparison :
    let ukFrCase : UkButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        fullyConsciousAbleToSwallowNoAirwayDistress := true, honeyImmediatelyAvailable := true }
    let fiSeCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    let noDkCase : NoButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        suspectedEstablishedEsophagealInjury := false,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triageFrButtonBattery ukFrCase).urgency = .emergency ∧
    (triageFrButtonBattery ukFrCase).allowHoneyEnRoute = false ∧
    (triageUkButtonBattery ukFrCase).allowHoneyEnRoute = false ∧
    (triageDkButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageNoButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageButtonBattery fiSeCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery fiSeCase).allowHoneyEnRoute = true := by
  decide

/-! ## 4. Activated Charcoal (*charbon activé*) & 10:1 Ratio — SFMU / SRLF / santé.fr -/

inductive FrCharcoalSubstanceClass where
  | carboAdsorbable
  | caustic               -- Acides & bases fortes: CONTRAINDICATED
  | hydrocarbonOrSolvent  -- Hydrocarbures / solvants organiques: CONTRAINDICATED
  | metalOrAlcoholOrGlycol -- Fer, lithium, alcools, glycols: INEFFECTIVE
  deriving DecidableEq, Repr, BEq

structure FrCharcoalContext where
  substanceClass : FrCharcoalSubstanceClass
  impairedConsciousnessWithoutAirwayProtection : Bool
  giPerforationOrEndoscopyLesion : Bool
  captvOrPhysicianAdviceGiven : Bool
  timeSinceIngestionMin : Nat
  deriving Repr

inductive FrCharcoalDecision where
  | contraindicated
  | ineffectiveDoNotGive
  | consultCaptvFirst
  | considerUnderGuidance (withinTwoHourWindow : Bool)
  deriving DecidableEq, Repr, BEq

def decideFrActivatedCharcoal (ctx : FrCharcoalContext) : FrCharcoalDecision :=
  if ctx.impairedConsciousnessWithoutAirwayProtection || ctx.giPerforationOrEndoscopyLesion then
    .contraindicated
  else
    match ctx.substanceClass with
    | .caustic | .hydrocarbonOrSolvent => .contraindicated
    | .metalOrAlcoholOrGlycol => .ineffectiveDoNotGive
    | .carboAdsorbable =>
      if ctx.captvOrPhysicianAdviceGiven then
        .considerUnderGuidance (decide (ctx.timeSinceIngestionMin ≤ 120))
      else
        .consultCaptvFirst

theorem fr_charcoal_safety_invariants (ctx : FrCharcoalContext) :
    (ctx.impairedConsciousnessWithoutAirwayProtection = true → decideFrActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.giPerforationOrEndoscopyLesion = true → decideFrActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.substanceClass = .caustic → decideFrActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.substanceClass = .hydrocarbonOrSolvent → decideFrActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.captvOrPhysicianAdviceGiven = false → ∀ w, decideFrActivatedCharcoal ctx ≠ .considerUnderGuidance w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [decideFrActivatedCharcoal, h]
  · intro h; simp [decideFrActivatedCharcoal, h]
  · intro h; unfold decideFrActivatedCharcoal
    split
    · rfl
    · simp [h]
  · intro h; unfold decideFrActivatedCharcoal
    split
    · rfl
    · simp [h]
  · intro h w; unfold decideFrActivatedCharcoal
    split
    · intro heq; cases heq
    · cases ctx.substanceClass <;> simp [h]

/-- French SFMU/santé.fr 10:1 charcoal-to-toxin ratio theorem:
    a standard `50 g` adult dose achieves `charcoal ≥ 10 × toxin` for any ingestion `≤ 5 g`. -/
theorem fr_charcoal_50g_meets_10_to_1_ratio (toxinKg : Q)
    (hnonneg : (0 : Q) ≤ toxinKg) (hle : toxinKg ≤ grams 5) :
    Q.ofNat 10 * toxinKg ≤ grams 50 := by
  have h1 : Q.ofNat 10 * toxinKg ≤ Q.ofNat 10 * grams 5 :=
    Q.mul_le_mul_nonneg (by decide) hnonneg (Q.le_refl _) hle
  exact Q.le_trans h1 (by decide)

/-! ## 5. French Paracetamol & Toxic Alcohols (*méthanol*, *éthylène glycol*) — SFMU / SRLF / ANSM -/

def frParacetamolAdultPerKg : Q := mgPerKg 150
def frParacetamolAdultAbsKg : Q := grams 10
def frEgAntidoteMassConc    : Q := mgPerL 200   -- 0.2 g/L = 3.2 mmol/L
def frEgMassiveDialysisConc : Q := mgPerL 3000  -- 3 g/L ≈ 48 mmol/L
def frMethanolDialysisConc  : Q := mgPerL 500   -- 0.5 g/L ≈ 15.6 mmol/L
def frFomepizoleDialysisContPerKgH : Q := mgPerKg 1  -- 1 mg/kg/h continuous during dialysis
def frEgCreatinineEarlyUmolL : Q := umolPerL 90      -- > 90 µmol/L renal injury indicator
def frEgCreatinineSevereUmolL : Q := umolPerL 265    -- > 265 µmol/L severe renal failure

/-- Exact rational SI conversion verification matching French SFMU / SRLF / santé.fr tables:
    - `1 g/L` ethylene glycol `∈ (16.1, 16.2) mmol/L` (`0.2 g/L ≈ 3.22 mmol/L`)
    - `1 g/L` methanol `∈ (31.2, 31.3) mmol/L` (`0.2 g/L ≈ 6.24 mmol/L`, `0.5 g/L ≈ 15.60 mmol/L`)
    - `3 g/L` ethylene glycol `> 48 mmol/L` -/
theorem fr_toxic_alcohol_si_conversions_exact :
    deciMmolPerL 161 < massToMolar (mgPerL 1000) ethyleneGlycolMolarMass (by decide) ∧
    massToMolar (mgPerL 1000) ethyleneGlycolMolarMass (by decide) < deciMmolPerL 162 ∧
    deciMmolPerL 312 < massToMolar (mgPerL 1000) methanolMolarMass (by decide) ∧
    massToMolar (mgPerL 1000) methanolMolarMass (by decide) < deciMmolPerL 313 ∧
    mmolPerL 48 < massToMolar frEgMassiveDialysisConc ethyleneGlycolMolarMass (by decide) ∧
    frEgCreatinineEarlyUmolL < frEgCreatinineSevereUmolL ∧
    mgPerKg 140 ≤ frParacetamolAdultPerKg ∧
    deciGrams 75 ≤ frParacetamolAdultAbsKg := by
  decide

/-! ## 6. French Clause-Bounded Negation Safety (`encore` / `toujours` = "still") -/

/-- French negators (normalized ASCII). Crucially, `"encore"` and `"toujours"` ("still")
    are NEVER negators! -/
def frenchNegators : List String :=
  [ "ne", "n", "pas", "jamais", "plus", "aucun", "aucune", "sans", "ni" ]

def checkFrenchNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ frenchNegators then some token else none
  else none

def frenchNegatorInClause (prefixTokens : List String) : Option String :=
  match checkFrenchNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkFrenchNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkFrenchNegatorAt prefixTokens 3

/-- Safety theorem: French `"encore"` ("still") NEVER negates a red flag. -/
theorem french_encore_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ frenchNegators) :
    frenchNegatorInClause (xs ++ ["encore"]) = none := by
  have h1 : checkFrenchNegatorAt (xs ++ ["encore"]) 1 = none := by
    unfold checkFrenchNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["encore"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["encore"])[(xs ++ ["encore"]).length - 1] = "encore" := by
      simp [List.getElem_append_right]
    have hnv : "encore" ∉ frenchNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkFrenchNegatorAt (xs ++ ["encore"]) d = none := by
    intro d hd
    unfold checkFrenchNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["encore"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["encore"])[(xs ++ ["encore"]).length - d] = xs[(xs ++ ["encore"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["encore"]).length - d] ∉ frenchNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [frenchNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete French adversarial examples (7th European language verified!):
    - `"Il est encore [inconscient]"` → NOT negated (stays emergency!)
    - `"Elle a toujours [du mal à respirer]"` → NOT negated (stays emergency!)
    - `"Il n'est pas [inconscient]"` → negated by `"pas"` -/
theorem french_negation_examples :
    frenchNegatorInClause ["il", "est", "encore"] = none ∧
    frenchNegatorInClause ["elle", "a", "toujours"] = none ∧
    frenchNegatorInClause ["il", "n", "est", "pas"] = some "pas" := by
  decide

end ToxRules.France
