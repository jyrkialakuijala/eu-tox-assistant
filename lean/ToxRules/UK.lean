import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.BodyMass
import ToxRules.DoseAssessment
import ToxRules.Finland
import ToxRules.Sweden
import ToxRules.Norway
import ToxRules.Denmark

/-!
# United Kingdom Clinical Emergency Toxicology Rules (`GB` — MHRA / RCEM / NPIS / TOXBASE / NHS / BNF)

Formalizes the clinical emergency toxicology rules used in the United Kingdom, sourced from:
- **MHRA** (2012 Drug Safety Update: single `100 mg/L` at 4 h paracetamol treatment line,
  `15 mg/L` at 15 h).
- **RCEM** (Royal College of Emergency Medicine: SNAP 12-hour 2-bag acetylcysteine protocol,
  button battery pre-hospital honey & immediate ED guidance).
- **NPIS / TOXBASE** (professionals-only poisons information service; public routed to
  **NHS 111** / **NHS 24** or **GP** in Northern Ireland, and **`999`** in emergencies;
  **Samaritans `116 123`**).
- **NHS** (`nhs.uk`) & **BNF** (activated charcoal, adder bite, salicylate, ibuprofen, iron).

Modules formalized here:
1. **SNAP 12-hour 2-bag NAC protocol & MHRA `100 mg/L` paracetamol rules**:
   - Bag 1: `100 mg/kg` over `2 h`; Bag 2: `200 mg/kg` over `10 h` = exact `300 mg/kg` over
     `12 h` (same total dose as DK/CH 20 h 2-bag, compressed to `12 h`), capped at `110 kg`
     (`≤ 33 g` max total dose for any body mass).
   - 10-hour blood draw stop criteria (`paracetamol < 20 mg/L` [or `< 10 mg/L` strict variant],
     `INR ≤ 1.3`, normal `ALT`, no clinical liver symptoms); otherwise extend with Bag 3
     (`+ 200 mg/kg` over `10 h`).
   - MHRA `100 mg/L` @ 4 h single treatment line (`NomogramLine.treatment100`) and UK
     ingested-dose assessment threshold `75 mg/kg`.
2. **Activated charcoal (NPIS / BNF)**: `50 g` adult, `1 g/kg` child, optimal within `1 h`;
   strict contraindications (unprotected airway / reduced GCS / seizure risk without
   intubation, corrosives, hydrocarbons); ineffective for iron, lithium, alcohols, heavy metals;
   mandatory clinical consultation (NHS 111 / 999 / NPIS).
3. **UK Adder bite (*Vipera berus*, NHS / TOXBASE)**: Call `999`, hospital observation
   `≥ 24 h`, paracetamol for analgesia, **NSAIDs (ibuprofen/aspirin) strictly avoided**
   (bleeding/coagulopathy risk), NO tourniquet, cutting, or sucking.
4. **Button battery ingestion (RCEM / NHS / TOXBASE)**: Always `999` / ED (`Urgency.emergency`,
   esophageal necrosis within `2 h`), honey `10 mL` q10 min ONLY if `age ≥ 12 m` (infant
   botulism ban `< 12 m`), `≤ 12 h`, fully conscious & able to swallow without airway distress,
   never delaying ED; proves the **5-country European comparison** (`UK`/`DK`/`NO`/`FI` vs. `SE`).
5. **UK TOXBASE Salicylate, Ibuprofen & Iron thresholds**:
   - Salicylate: `< 120`, `120–250`, `250–500`, `≥ 500 mg/kg`; plasma `> 350 mg/L`
     (`≈ 2.5 mmol/L`) significant, `> 700 mg/L` (`≈ 5.1 mmol/L`) severe / haemodialysis.
   - Ibuprofen: `< 100`, `100–400`, `> 400 mg/kg` severe toxicity.
   - Iron (elemental): `< 20`, `20–60`, `> 60` systemic, `> 120 mg/kg` potentially lethal.
   - Proves **`six_region_european_threshold_summary`** across DACH, FI, SE, NO, DK, and UK.
6. **English `"still"` negation safety** (`ToxRules.Triage.negatorInClause`): Proves
   `"still"` NEVER negates an English red flag (*"he is still unconscious"*,
   *"she is still not breathing"*).
-/

namespace ToxRules.UK

open ToxRules.DoseAssessment
open ToxRules.Triage
open ToxRules.Finland
open ToxRules.Sweden
open ToxRules.Norway
open ToxRules.Denmark

/-! ## 1. SNAP 12-Hour 2-Bag Acetylcysteine Protocol (RCEM / NPIS / TOXBASE) -/

def ukParacetamolReferralPerKg : Q := mgPerKg 75    -- TOXBASE / NHS lower assessment threshold
def ukSnapBag1PerKg            : Q := mgPerKg 100   -- Over 2 hours
def ukSnapBag2PerKg            : Q := mgPerKg 200   -- Over 10 hours
def ukSnapBag1Hours            : Nat := 2
def ukSnapBag2Hours            : Nat := 10
def ukSnapTotalHours           : Nat := ukSnapBag1Hours + ukSnapBag2Hours
def ukSnapWeightCapKg          : Q := Q.ofNat 110   -- NPIS/TOXBASE max dosing weight cap
def ukSnapBloodDrawHour        : Nat := 10          -- 2 h before end of Bag 2
def ukSnapExtendBagPerKg       : Q := mgPerKg 200   -- Extension infusion over 10 h

def ukSnapEffectiveWeightKg (bodyMassKg : Q) : Q :=
  Q.minQ bodyMassKg ukSnapWeightCapKg

def ukSnapInitialCourseTotalKg (bodyMassKg : Q) : Q :=
  ukSnapEffectiveWeightKg bodyMassKg * (ukSnapBag1PerKg + ukSnapBag2PerKg)

/-- **SNAP Protocol Equivalence & Weight-Cap Theorem**:
    1. SNAP delivers the EXACT same `300 mg/kg` cumulative NAC dose as Denmark/Switzerland's
       20-hour 2-bag regimen, compressed into `12 h < 20 h`.
    2. For ANY patient weight (including `> 110 kg`), the `110 kg` weight cap guarantees the
       initial SNAP course NEVER exceeds `33 g` (`dkNacTotalDoseKg` exact equivalence!). -/
theorem uk_snap_totals_and_weight_cap (bodyMassKg : Q) (hm : (0 : Q) ≤ bodyMassKg) :
    ukSnapTotalHours = 12 ∧
    ukSnapTotalHours < dkNacTotalHours ∧
    ukSnapBloodDrawHour + 2 = ukSnapTotalHours ∧
    Q.equiv (ukSnapBag1PerKg + ukSnapBag2PerKg) (mgPerKg 300) ∧
    Q.equiv (ukSnapBag1PerKg + ukSnapBag2PerKg) (dkNacBag1PerKg + dkNacBag2PerKg) ∧
    Q.equiv (ukSnapInitialCourseTotalKg (Q.ofNat 110)) (grams 33) ∧
    Q.equiv (ukSnapInitialCourseTotalKg (Q.ofNat 140)) (grams 33) ∧
    ukSnapInitialCourseTotalKg bodyMassKg ≤ grams 33 := by
  refine ⟨rfl, by decide, rfl, by decide, by decide, by decide, by decide, ?_⟩
  unfold ukSnapInitialCourseTotalKg ukSnapEffectiveWeightKg
  have h1 : Q.minQ bodyMassKg ukSnapWeightCapKg ≤ ukSnapWeightCapKg := Q.minQ_le_right _ _
  have h0 : (0 : Q) ≤ Q.minQ bodyMassKg ukSnapWeightCapKg := Q.le_minQ hm (by decide)
  have hmul : Q.minQ bodyMassKg ukSnapWeightCapKg * (ukSnapBag1PerKg + ukSnapBag2PerKg) ≤
      ukSnapWeightCapKg * (ukSnapBag1PerKg + ukSnapBag2PerKg) :=
    Q.mul_le_mul_nonneg h0 (by decide) h1 (Q.le_refl _)
  exact Q.le_trans hmul (by decide)

/-- SNAP 10-hour blood draw stop criteria (RCEM / NPIS / NHS).
    Standard paracetamol stop cut-off: `< 20 mg/L` (with stricter `< 10 mg/L` NHS trust variant);
    `INR ≤ 1.3` (`13/10`); normal `ALT` (`< 100 U/L` and not more than doubled); no liver symptoms. -/
def ukSnapStopParacetamolMax : Q := mgPerL 20
def ukSnapStopParacetamolStrict : Q := mgPerL 10
def ukSnapStopInrMax : Q := ⟨13, 10, by omega⟩  -- 1.3
def ukSnapStopAltMaxUL : Q := Q.ofNat 100

structure Snap10hBloods where
  paracetamolConc : Q
  inr : Q
  altUL : Q
  altMoreThanDoubled : Bool
  hasLiverSymptoms : Bool
  deriving Repr

inductive SnapContinuationDecision where
  | mayStopAt12h
  | extendInfusionBag3
  deriving DecidableEq, Repr, BEq

def decideSnapContinuation (b : Snap10hBloods) (paracetamolLimit : Q := ukSnapStopParacetamolMax) :
    SnapContinuationDecision :=
  let ok :=
    decide (b.paracetamolConc < paracetamolLimit) &&
    decide (b.inr ≤ ukSnapStopInrMax) &&
    decide (b.altUL < ukSnapStopAltMaxUL) &&
    !b.altMoreThanDoubled &&
    !b.hasLiverSymptoms
  if ok then .mayStopAt12h else .extendInfusionBag3

/-- Safety theorem: Failing ANY single SNAP 10-hour criterion forces extended Bag 3 NAC
    (`paracetamol ≥ limit`, `INR > 1.3`, `ALT ≥ 100`, doubled `ALT`, or liver symptoms). -/
theorem uk_snap_extends_if_any_criterion_fails (b : Snap10hBloods)
    (h : ukSnapStopParacetamolMax ≤ b.paracetamolConc ∨
         ukSnapStopInrMax < b.inr ∨
         ukSnapStopAltMaxUL ≤ b.altUL ∨
         b.altMoreThanDoubled = true ∨
         b.hasLiverSymptoms = true) :
    decideSnapContinuation b = .extendInfusionBag3 := by
  unfold decideSnapContinuation
  rcases h with h1 | h2 | h3 | h4 | h5
  · have hnot : ¬ (b.paracetamolConc < ukSnapStopParacetamolMax) := fun hlt => Q.not_le_of_lt hlt h1
    simp [hnot]
  · have hnot : ¬ (b.inr ≤ ukSnapStopInrMax) := Q.not_le_of_lt h2
    simp [hnot]
  · have hnot : ¬ (b.altUL < ukSnapStopAltMaxUL) := fun hlt => Q.not_le_of_lt hlt h3
    simp [hnot]
  · simp [h4]
  · simp [h5]

/-- Stricter NHS trust variant (`< 10 mg/L`) NEVER stops when the standard `< 20 mg/L`
    criterion requires extension. -/
theorem uk_snap_strict_10_mgL_implies_standard_20_mgL (b : Snap10hBloods)
    (hStrict : decideSnapContinuation b ukSnapStopParacetamolStrict = .mayStopAt12h) :
    decideSnapContinuation b ukSnapStopParacetamolMax = .mayStopAt12h := by
  unfold decideSnapContinuation at hStrict ⊢
  dsimp only at hStrict ⊢
  split at hStrict
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    have hlt20 : b.paracetamolConc < ukSnapStopParacetamolMax :=
      Q.lt_of_lt_of_le hcond.1.1.1.1 (by decide)
    simp [hlt20, hcond.1.1.1.2, hcond.1.1.2, hcond.1.2, hcond.2]
  · cases hStrict

/-! ## 2. Activated Charcoal (NPIS / BNF / TOXBASE) -/

inductive UkCharcoalSubstanceClass where
  | adsorbableToxin
  | corrosive                  -- Strong acids/alkalis: CONTRAINDICATED (obscures endoscopy)
  | hydrocarbon                -- Petroleum distillates/gasoline/kerosene: CONTRAINDICATED
  | ironLithiumAlcoholOrMetal  -- Poorly adsorbed: INEFFECTIVE
  deriving DecidableEq, Repr, BEq

structure UkCharcoalContext where
  substanceClass : UkCharcoalSubstanceClass
  unprotectedAirwayOrReducedGcs : Bool
  clinicalAdviceGiven : Bool   -- NHS 111 / 999 / ED / NPIS
  timeSinceIngestionMin : Nat
  deriving Repr

inductive UkCharcoalDecision where
  | contraindicated
  | ineffectiveDoNotGive
  | seekClinicalAdviceFirst
  | considerUnderGuidance (withinOptimalOneHour : Bool)
  deriving DecidableEq, Repr, BEq

def decideUkActivatedCharcoal (ctx : UkCharcoalContext) : UkCharcoalDecision :=
  if ctx.unprotectedAirwayOrReducedGcs then
    .contraindicated
  else
    match ctx.substanceClass with
    | .corrosive | .hydrocarbon => .contraindicated
    | .ironLithiumAlcoholOrMetal => .ineffectiveDoNotGive
    | .adsorbableToxin =>
      if ctx.clinicalAdviceGiven then
        .considerUnderGuidance (decide (ctx.timeSinceIngestionMin ≤ 60))
      else
        .seekClinicalAdviceFirst

theorem uk_charcoal_safety_invariants (ctx : UkCharcoalContext) :
    (ctx.unprotectedAirwayOrReducedGcs = true → decideUkActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.substanceClass = .corrosive → decideUkActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.substanceClass = .hydrocarbon → decideUkActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.clinicalAdviceGiven = false → ∀ w, decideUkActivatedCharcoal ctx ≠ .considerUnderGuidance w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [decideUkActivatedCharcoal, h]
  · intro h; unfold decideUkActivatedCharcoal
    split
    · rfl
    · simp [h]
  · intro h; unfold decideUkActivatedCharcoal
    split
    · rfl
    · simp [h]
  · intro h w; unfold decideUkActivatedCharcoal
    split
    · intro heq; cases heq
    · cases ctx.substanceClass <;> simp [h]

/-- UK BNF/NPIS charcoal single dose (kg): child `1 g/kg` (capped at `50 g`), adult `50 g`. -/
def ukCharcoalSingleDoseKg (isChild : Bool) (bodyMassKg : Q) : Q :=
  if isChild then Q.minQ (bodyMassKg * grams 1) (grams 50) else grams 50

theorem uk_charcoal_dose_capped_at_50g (isChild : Bool) (m : Q) :
    ukCharcoalSingleDoseKg isChild m ≤ grams 50 := by
  unfold ukCharcoalSingleDoseKg
  cases isChild
  · exact Q.le_refl _
  · exact Q.minQ_le_right _ _

/-! ## 3. UK Adder Bite (*Vipera berus*, NHS / TOXBASE) -/

structure UkAdderBiteGuidance where
  urgency : Urgency
  minHospitalObservationHours : Nat
  paracetamolAnalgesiaAllowed : Bool
  forbidNsaidsAndAspirin : Bool      -- Bleeding / coagulopathy risk with adder venom
  forbidTourniquetCutOrSuck : Bool
  immobilizeLimb : Bool
  deriving DecidableEq, Repr, BEq

/-- UK NHS / TOXBASE adder bite rule: dial `999` / immediate ED, observe `≥ 24 h`,
    use paracetamol (NEVER NSAIDs/aspirin), immobilize limb, NEVER tourniquet/cut/suck. -/
def ukAdderBiteGuidance : UkAdderBiteGuidance :=
  { urgency := .emergency
    minHospitalObservationHours := 24
    paracetamolAnalgesiaAllowed := true
    forbidNsaidsAndAspirin := true
    forbidTourniquetCutOrSuck := true
    immobilizeLimb := true }

theorem uk_adder_bite_invariants :
    ukAdderBiteGuidance.urgency = .emergency ∧
    ukAdderBiteGuidance.minHospitalObservationHours = 24 ∧
    ukAdderBiteGuidance.forbidNsaidsAndAspirin = true ∧
    ukAdderBiteGuidance.forbidTourniquetCutOrSuck = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. UK Button Battery Ingestion (RCEM / NHS / TOXBASE) & 5-Country Comparison -/

structure UkButtonBatteryInput where
  ageMonths : Nat
  timeSinceIngestionHours : Nat
  fullyConsciousAbleToSwallowNoAirwayDistress : Bool
  honeyImmediatelyAvailable : Bool
  deriving Repr

/-- UK RCEM / TOXBASE button battery protocol:
    - ALWAYS `emergency` (`999` / ED; esophageal necrosis within `2 h`).
    - Honey `10 mL` (2 tsp) q10 min max `6` doses (`60 mL`) ONLY IF `age ≥ 12 months`
      (infant botulism ban `< 12 m`), `time ≤ 12 h`, fully conscious & able to swallow
      without airway distress, immediately available, NEVER delaying ED! -/
def triageUkButtonBattery (inp : UkButtonBatteryInput) : ButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours ≤ 12) &&
    inp.fullyConsciousAbleToSwallowNoAirwayDistress &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    allowHoneyEnRoute := honeyOk
    honeyDoseMl := if honeyOk then 10 else 0
    honeyIntervalMin := if honeyOk then 10 else 0
    honeyMaxDoses := if honeyOk then 6 else 0
    delayTransportForHoney := false
    allowOtherFoodOrDrink := false }

theorem uk_infant_under_12m_never_given_honey (inp : UkButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triageUkButtonBattery inp).urgency = .emergency ∧
    (triageUkButtonBattery inp).allowHoneyEnRoute = false := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  exact ⟨rfl, by simp [triageUkButtonBattery, hnot]⟩

/-- **5-Country European Button-Battery Infant-Honey Theorem (`UK`, `DK`, `NO`, `FI`, `SE`)**:
    For a 6-month-old infant 1 h post-ingestion with honey on hand, ALL 5 countries force
    `Urgency.emergency` with no transport delay; UK, Denmark, Norway, and Finland strictly
    forbid honey `< 12 m` (infant botulism), while Swedish regional guidance permits it. -/
theorem five_country_button_battery_comparison :
    let ukCase : UkButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        fullyConsciousAbleToSwallowNoAirwayDistress := true, honeyImmediatelyAvailable := true }
    let fiSeCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    let noDkCase : NoButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        suspectedEstablishedEsophagealInjury := false,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triageUkButtonBattery ukCase).urgency = .emergency ∧
    (triageUkButtonBattery ukCase).allowHoneyEnRoute = false ∧
    (triageDkButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageNoButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageButtonBattery fiSeCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery fiSeCase).allowHoneyEnRoute = true := by
  decide

/-! ## 5. UK TOXBASE Salicylate, Ibuprofen & Iron Thresholds + 6-Region Summary -/

/-- UK TOXBASE salicylate dose bands (`< 120`, `120–250`, `250–500`, `≥ 500 mg/kg`)
    and plasma concentration thresholds (`> 350 mg/L` significant, `> 700 mg/L` severe/dialysis). -/
def ukSalicylateBands : List DoseBand :=
  [ { id := "minimal", upper := some (mgPerKg 120) }
  , { id := "mild_to_moderate", upper := some (mgPerKg 250) }
  , { id := "moderate_to_severe", upper := some (mgPerKg 500) }
  , { id := "severe_potentially_fatal", upper := none } ]

def ukSalicylatePlasmaSignificant : Q := mgPerL 350
def ukSalicylatePlasmaSevereDialysis : Q := mgPerL 700

/-- UK TOXBASE ibuprofen dose bands (`< 100`, `100–400`, `> 400 mg/kg` severe). -/
def ukIbuprofenBands : List DoseBand :=
  [ { id := "minimal", upper := some (mgPerKg 100) }
  , { id := "mild_to_moderate", upper := some (mgPerKg 400) }
  , { id := "severe", upper := none } ]

/-- UK TOXBASE elemental iron thresholds (`< 20`, `20–60`, `> 60` systemic, `> 120` lethal). -/
def ukIronMinimalUpper : Q := mgPerKg 20
def ukIronSystemicLower : Q := mgPerKg 60
def ukIronPotentiallyLethal : Q := mgPerKg 120

/-- **6-Region European Clinical Toxicology Ordering Theorem (DACH, FI, SE, NO, DK, UK)**:
    1. Paracetamol ingested assessment: `75` (UK/NO/DK risk) `< 125` (DK) `< 140` (DACH) `< 150` (FI/SE/NO).
    2. Paracetamol 4 h nomogram: `100 mg/L` (UK MHRA) `< 150 mg/L` (DACH/US/Nordic) `< 200 mg/L` (original).
    3. Salicylate ingested: `100` (DE child) `< 120` (UK/NO child) `< 125` (SE/DK) `< 150` (Temple/NO hosp) `< 250` `< 500 mg/kg`;
       plasma: `350 < 700 mg/L`.
    4. Ibuprofen ingested: `80` (FI symptom) `< 100` (UK mild–mod) `< 200` (SE/NO/DK hospital) `< 400 mg/kg` (UK severe).
    5. Iron elemental: `20` (UK/FI/CH/core) `< 30` (SE/NO/DK) `< 50` (NO deferoxamine) `< 60` (UK/FI/SE severe) `< 80` (NO lethal) `< 120 mg/kg` (UK lethal). -/
theorem six_region_european_threshold_summary :
    ukParacetamolReferralPerKg < dkParacetamolStandardPerKg ∧
    dkParacetamolStandardPerKg < mgPerKg 140 ∧
    mgPerKg 140 < fiParacetamolStandardPerKg ∧
    NomogramLine.treatment100.refConcAt4h < NomogramLine.treatment150.refConcAt4h ∧
    NomogramLine.treatment150.refConcAt4h < NomogramLine.original200.refConcAt4h ∧
    mgPerKg 100 < mgPerKg 120 ∧
    mgPerKg 120 < seSalicylateToxicPerKg ∧
    seSalicylateToxicPerKg < mgPerKg 150 ∧
    ukSalicylatePlasmaSignificant < ukSalicylatePlasmaSevereDialysis ∧
    fiIbuprofenOverdoseSymptomLower < mgPerKg 100 ∧
    mgPerKg 100 < seIbuprofenHospitalThreshold ∧
    seIbuprofenHospitalThreshold < mgPerKg 400 ∧
    ukIronMinimalUpper < noIronSystemicRiskPerKg ∧
    noIronSystemicRiskPerKg < noIronDeferoxaminePerKg ∧
    noIronDeferoxaminePerKg < ukIronSystemicLower ∧
    ukIronSystemicLower < noIronLethalLowerPerKg ∧
    noIronLethalLowerPerKg < ukIronPotentiallyLethal := by
  decide

/-! ## 6. English `"still"` Negation Safety (`ToxRules.Triage.negatorInClause`) -/

/-- Safety theorem: English `"still"` NEVER negates a red flag (parallel to German `"noch"`,
    Finnish `"vielä"`, Swedish `"fortfarande"`, Norwegian `"fortsatt"`, Danish `"stadig"`). -/
theorem english_still_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, ¬ isDirectNegator t ∧ t ≠ "nor" ∧ t ≠ "noch") :
    negatorInClause (xs ++ ["still"]) = none := by
  have h1 : checkNegatorAt (xs ++ ["still"]) 1 = none := by
    unfold checkNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["still"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["still"])[(xs ++ ["still"]).length - 1] = "still" := by
      simp [List.getElem_append_right]
    have hnv : "still" ∉ verbNegators := by decide
    have hnd : "still" ∉ determinerNegators := by decide
    simp only [hget, hnv, hnd, correlativeFirst, determinerNegationWindow, ↓reduceIte]
    split <;> rfl
  have hcheck : ∀ d, d ≥ 2 → checkNegatorAt (xs ++ ["still"]) d = none := by
    intro d hd
    unfold checkNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["still"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["still"])[(xs ++ ["still"]).length - d] = xs[(xs ++ ["still"]).length - d] :=
        List.getElem_append_left hlt
      have ⟨hndir, hnnor, hnnoch⟩ := hNoNeg _ (List.getElem_mem hlt)
      have hnv : xs[(xs ++ ["still"]).length - d] ∉ verbNegators := fun hm => hndir (Or.inl hm)
      have hnd : xs[(xs ++ ["still"]).length - d] ∉ determinerNegators := fun hm => hndir (Or.inr hm)
      have hcorr : correlativeFirst xs[(xs ++ ["still"]).length - d] = none := by
        unfold correlativeFirst
        split
        · next heq => exact False.elim (hnnor heq)
        · next heq => exact False.elim (hnnoch heq)
        · rfl
      simp only [hget, hnv, hnd, hcorr, ↓reduceIte]
      split <;> rfl
    · rfl
  simp [negatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem english_still_adversarial_examples :
    negatorInClause ["he", "is", "still"] = none ∧
    negatorInClause ["she", "is", "still"] = none ∧
    negatorInClause ["he", "is", "not"] = some "not" := by
  decide

end ToxRules.UK
