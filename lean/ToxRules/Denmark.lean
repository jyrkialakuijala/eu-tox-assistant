import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.BodyMass
import ToxRules.DoseAssessment
import ToxRules.Finland
import ToxRules.Sweden
import ToxRules.Norway

/-!
# Danish Clinical Emergency Toxicology Rules (`DK` — Giftlinjen / Sundhed.dk / Lægehåndbogen)

Formalizes the clinical emergency toxicology rules used in Denmark, sourced from:
- **Giftlinjen**, Bispebjerg Hospital (Region Hovedstaden): 24/7 national poison line
  **`82 12 12 12`** (`+45 82 12 12 12`), medical emergency **`112`**, crisis line
  **Livslinien `70 201 201`** (daily 09:00–05:00).
- **Sundhed.dk** (*Lægehåndbogen* & *Patienthåndbogen*), **Region Nordjylland (`rn.dk`)**,
  **Sundhedsstyrelsen (`sst.dk`)**, **Fødevarestyrelsen**, and **SDU**.

Modules formalized here:
1. **Activated charcoal (`aktivt kul`)**: Contraindications (unprotected airway without
   intubation/anaesthesiology, GI perforation/obstruction, corrosives, low-viscosity
   hydrocarbons/petroleum), ineffectiveness (iron, lithium, alcohols), 3-tier Danish dosing
   (`< 4 y`: `12.5 g`; `4–12 y`: `1 g/kg`, typical `25 g`; `> 12 y`/adults: `50 g`, up to
   `100 g`), and the `200 g / 12 h` multi-dose ceiling.
2. **Paracetamol (`paracetamol`)**: Denmark's uniquely conservative standard acute threshold
   (**`> 125 mg/kg`** or **`> 6 g`** for `> 50 kg` — strictly below DACH `140 mg/kg`/`7.5 g`
   and FI/SE/NO `150 mg/kg`/`10–12 g`!), high-risk threshold (`> 75 mg/kg` or `> 4 g/day`),
   2-bag 20-hour NAC (`200 mg/kg` over 4 h + `100 mg/kg` over 16 h = `300 mg/kg` over `20 h`,
   weight cap at **`110 kg`** → max `33 g` total), and strict 20 h stop criteria
   (`P-ALAT < 70 U/L` AND undetectable `P-paracetamol`).
3. **Viper bite (`hugormebid`, *Vipera berus*)**: Mandatory physician assessment for ALL
   bites, rapid hospital care for risk groups (children, pregnant, elderly, chronic disease),
   immediate `112` for head/neck bite or systemic/anaphylactic symptoms, prohibition of
   cutting/sucking/tourniquet (*årepresse*) AND pre-assessment food/drink/alcohol/painkillers,
   and steroid/antihistamine invariance.
4. **Button battery (`knapcellebatteri`) & 4-Country Nordic Honey Comparison**: Always
   `emergency` (`112`), honey `10 mL` q10 min max 6 doses (`60 mL`) ONLY if `age ≥ 12 m`
   (Fødevarestyrelsen infant botulism ban `< 1 y`), `≤ 12 h`, no suspected tissue injury,
   never delaying transport; proves the complete 4-Nordic comparison (`DK`/`NO`/`FI` vs. `SE`).
5. **Lethal Danish wild mushrooms (`giftsvampe`)**: *Hvid fluesvamp* (*Amanita virosa*),
   *Grøn fluesvamp* (*Amanita phalloides*), *Puklet giftslørhat* (*Cortinarius rubellus*),
   and *Stenmorkel* (*Gyromitra esculenta*).
6. **Toxic alcohols (`metanol`, `etylenglykol`), Fomepizole & Ethanol fallback (`22–28 mmol/L`
   = `1.0–1.3 ‰`), Iron (`> 30 mg/kg`), Ibuprofen (`> 200 mg/kg`), and Salicylate (`> 125 mg/kg`
   / `> 8 g`)**.
7. **Danish clause-bounded negation safety**: `"stadig"`, `"stadigvaek"` (*stadigvæk*), and
   `"endnu"` ("still") NEVER negate a red flag, while `"ikke"`, `"aldrig"`, `"ingen"`,
   `"intet"`, `"uden"`, and correlative `"hverken ... eller"` negate within the same clause.
-/

namespace ToxRules.Denmark

open ToxRules.DoseAssessment
open ToxRules.Finland
open ToxRules.Sweden
open ToxRules.Norway

/-! ## 1. Activated Charcoal (`aktivt kul`) — Sundhed.dk / Lægehåndbogen / Giftlinjen -/

inductive DkCharcoalSubstanceClass where
  | adsorbableSubstance
  | corrosive                 -- Ætsende stoffer (stærke syrer/baser): CONTRAINDICATED
  | lowViscosityHydrocarbon   -- Benzin, dieselolie, lampeolie, tændvæske: CONTRAINDICATED
  | ironOrLithium             -- Jern, lithium: INEFFECTIVE (does not bind)
  | alcoholOrToxicAlcohol     -- Etanol, metanol, etylenglykol: INEFFECTIVE
  deriving DecidableEq, Repr, BEq

structure DkCharcoalContext where
  substanceClass : DkCharcoalSubstanceClass
  unprotectedAirwayWithoutIntubation : Bool
  giPerforationOrObstruction : Bool
  giftlinjenOrPhysicianConsulted : Bool
  deriving Repr

inductive DkCharcoalDecision where
  | contraindicated
  | ineffectiveDoNotGive
  | consultGiftlinjenFirst
  | considerUnderGuidance
  deriving DecidableEq, Repr, BEq

def decideDkActivatedCharcoal (ctx : DkCharcoalContext) : DkCharcoalDecision :=
  if ctx.unprotectedAirwayWithoutIntubation || ctx.giPerforationOrObstruction then
    .contraindicated
  else
    match ctx.substanceClass with
    | .corrosive | .lowViscosityHydrocarbon => .contraindicated
    | .ironOrLithium | .alcoholOrToxicAlcohol => .ineffectiveDoNotGive
    | .adsorbableSubstance =>
      if ctx.giftlinjenOrPhysicianConsulted then .considerUnderGuidance else .consultGiftlinjenFirst

theorem dk_charcoal_never_for_corrosives (ctx : DkCharcoalContext)
    (h : ctx.substanceClass = .corrosive) :
    decideDkActivatedCharcoal ctx = .contraindicated := by
  unfold decideDkActivatedCharcoal
  split
  · rfl
  · simp [h]

theorem dk_charcoal_never_for_hydrocarbons (ctx : DkCharcoalContext)
    (h : ctx.substanceClass = .lowViscosityHydrocarbon) :
    decideDkActivatedCharcoal ctx = .contraindicated := by
  unfold decideDkActivatedCharcoal
  split
  · rfl
  · simp [h]

theorem dk_charcoal_never_with_unprotected_airway_or_gi (ctx : DkCharcoalContext)
    (h : ctx.unprotectedAirwayWithoutIntubation = true ∨ ctx.giPerforationOrObstruction = true) :
    decideDkActivatedCharcoal ctx = .contraindicated := by
  rcases h with h1 | h2
  · simp [decideDkActivatedCharcoal, h1]
  · simp [decideDkActivatedCharcoal, h2]

theorem dk_charcoal_never_recommended_for_iron_lithium_alcohols (ctx : DkCharcoalContext)
    (h : ctx.substanceClass = .ironOrLithium ∨ ctx.substanceClass = .alcoholOrToxicAlcohol) :
    decideDkActivatedCharcoal ctx ≠ .considerUnderGuidance := by
  unfold decideDkActivatedCharcoal
  split
  · decide
  · rcases h with h1 | h2
    · simp [h1]
    · simp [h2]

theorem dk_charcoal_lay_never_unsupervised (ctx : DkCharcoalContext)
    (hNoConsult : ctx.giftlinjenOrPhysicianConsulted = false) :
    decideDkActivatedCharcoal ctx ≠ .considerUnderGuidance := by
  unfold decideDkActivatedCharcoal
  split
  · decide
  · cases ctx.substanceClass <;> simp [hNoConsult]

/-- Danish 3-tier initial activated charcoal dose (kg) and 12 h multi-dose cap (Sundhed.dk):
    - Children `< 4 years`: `12.5 g` (`125 / 10000 kg`)
    - Children `4–12 years`: `1 g/kg` (`bodyMassKg * 1 g`)
    - Adults & `> 12 years`: standard `50 g` (up to `100 g` in massive ingestions)
    - Multi-dose hard ceiling: `200 g` per `12 h`! -/
def dkCharcoalInitialDoseKg (ageYears : Nat) (bodyMassKg : Q) : Q :=
  if ageYears < 4 then ⟨125, 10000, by omega⟩   -- 12.5 g
  else if ageYears ≤ 12 then bodyMassKg * grams 1
  else grams 50

def dkCharcoalMultiDose12hCapKg : Q := grams 200

/-- Clamped 12-hour cumulative multi-dose charcoal mass (`initial + extraDoses * 20 g`,
    capped at `200 g`). -/
def dkCharcoalMultiDoseTotalKg (initialKg : Q) (extraDoses : Nat) : Q :=
  Q.minQ (initialKg + Q.ofNat extraDoses * grams 20) dkCharcoalMultiDose12hCapKg

theorem dk_charcoal_dosing_and_cap_sound (initialKg : Q) (n : Nat) :
    dkCharcoalMultiDoseTotalKg initialKg n ≤ dkCharcoalMultiDose12hCapKg ∧
    Q.equiv (dkCharcoalInitialDoseKg 2 (Q.ofNat 13)) ⟨125, 10000, by omega⟩ ∧
    Q.equiv (dkCharcoalInitialDoseKg 8 (Q.ofNat 25)) (grams 25) ∧
    Q.equiv (dkCharcoalInitialDoseKg 35 (Q.ofNat 75)) (grams 50) := by
  exact ⟨Q.minQ_le_right _ _, by decide, by decide, by decide⟩

/-! ## 2. Danish Paracetamol Thresholds, 2-Bag 20 h NAC (110 kg Cap) & Stop Criteria -/

/-- Denmark's acute paracetamol thresholds (Region Nordjylland / Sundhed.dk):
    - High-risk patients: `> 75 mg/kg` (or `> 4 g/day` repeated)
    - Standard acute threshold: **`> 125 mg/kg`** OR **`> 6 g`** (adults / `> 50 kg`) —
      strictly the most conservative standard threshold across DACH, FI, SE, NO, and DK! -/
def dkParacetamolRiskPerKg      : Q := mgPerKg 75
def dkParacetamolStandardPerKg  : Q := mgPerKg 125
def dkParacetamolAdultAbsKg     : Q := grams 6
def dkParacetamolRiskDailyAbsKg : Q := grams 4

/-- Danish 2-bag 20-hour NAC protocol (DLI / Sundhed.dk):
    - Bag 1: `200 mg/kg` over `4 h`
    - Bag 2: `100 mg/kg` over `16 h`
    - Total: `300 mg/kg` over `20 h`, with effective dosing body mass capped at **`110 kg`**
      (max total NAC dose = `33 g`). -/
def dkNacWeightCapKg : Q := Q.ofNat 110
def dkNacBag1PerKg   : Q := mgPerKg 200
def dkNacBag2PerKg   : Q := mgPerKg 100
def dkNacTotalHours  : Nat := 4 + 16

def dkNacEffectiveWeightKg (bodyMassKg : Q) : Q :=
  Q.minQ bodyMassKg dkNacWeightCapKg

def dkNacTotalDoseKg (bodyMassKg : Q) : Q :=
  dkNacEffectiveWeightKg bodyMassKg * (dkNacBag1PerKg + dkNacBag2PerKg)

/-- Safety theorem: Danish 2-bag NAC totals `300 mg/kg` over `20 h`, and for ANY patient
    body mass (including `> 110 kg`), the weight-capped total dose NEVER exceeds `33 g`! -/
theorem dk_nac_weight_cap_and_totals (bodyMassKg : Q) (hm : (0 : Q) ≤ bodyMassKg) :
    dkNacTotalHours = 20 ∧
    Q.equiv (dkNacBag1PerKg + dkNacBag2PerKg) (mgPerKg 300) ∧
    Q.equiv (dkNacTotalDoseKg (Q.ofNat 110)) (grams 33) ∧
    Q.equiv (dkNacTotalDoseKg (Q.ofNat 150)) (grams 33) ∧
    dkNacTotalDoseKg bodyMassKg ≤ grams 33 := by
  refine ⟨rfl, by decide, by decide, by decide, ?_⟩
  unfold dkNacTotalDoseKg dkNacEffectiveWeightKg
  have h1 : Q.minQ bodyMassKg dkNacWeightCapKg ≤ dkNacWeightCapKg := Q.minQ_le_right _ _
  have h0 : (0 : Q) ≤ Q.minQ bodyMassKg dkNacWeightCapKg := Q.le_minQ hm (by decide)
  have hmul : Q.minQ bodyMassKg dkNacWeightCapKg * (dkNacBag1PerKg + dkNacBag2PerKg) ≤
      dkNacWeightCapKg * (dkNacBag1PerKg + dkNacBag2PerKg) :=
    Q.mul_le_mul_nonneg h0 (by decide) h1 (Q.le_refl _)
  exact Q.le_trans hmul (by decide)

/-- Danish 20-hour NAC stop criteria (Sundhed.dk):
    NAC may stop after 20 h ONLY IF `P-ALAT < 70 U/L` (normal) AND `P-paracetamol` is
    undetectable (`0`) AND coagulation (`INR`) is normal. -/
def dkAlatNormalUpperUL : Q := Q.ofNat 70

def dkMayStopNacAt20h (alatUL : Q) (paracetamolDetectable : Bool) (coagNormal : Bool) : Bool :=
  decide (alatUL < dkAlatNormalUpperUL) && !paracetamolDetectable && coagNormal

theorem dk_nac_continues_if_paracetamol_detectable_or_alat_elevated
    (alatUL : Q) (det coag : Bool)
    (h : det = true ∨ dkAlatNormalUpperUL ≤ alatUL ∨ coag = false) :
    dkMayStopNacAt20h alatUL det coag = false := by
  unfold dkMayStopNacAt20h
  rcases h with h1 | h2 | h3
  · simp [h1]
  · have hnot : ¬ (alatUL < dkAlatNormalUpperUL) := fun hlt => Q.not_le_of_lt hlt h2
    simp [hnot]
  · simp [h3]

/-- **Pan-European Paracetamol Threshold Ordering (5 Regions / 8 Countries)**:
    - Per-kg: `75` (DK/NO risk) `< 125` (DK standard) `< 140` (DACH) `< 150` (FI/SE/NO standard)
      `< 200` (SE child `< 6 y`) `< 400` (FI massive) `< 500` (NO massive).
    - Adult absolute mass: `4 g` (DK risk daily) `< 6 g` (DK acute) `< 7.5 g` (DACH)
      `< 10 g` (FI/SE) `< 12 g` (NO) `< 30 g` (FI massive). -/
theorem pan_european_paracetamol_ordering :
    dkParacetamolRiskPerKg < dkParacetamolStandardPerKg ∧
    dkParacetamolStandardPerKg < mgPerKg 140 ∧
    mgPerKg 140 < fiParacetamolStandardPerKg ∧
    fiParacetamolStandardPerKg < seParacetamolChildUnder6PerKg ∧
    seParacetamolChildUnder6PerKg < fiParacetamolMassivePerKg ∧
    fiParacetamolMassivePerKg < noParacetamolMassivePerKg ∧
    dkParacetamolRiskDailyAbsKg < dkParacetamolAdultAbsKg ∧
    dkParacetamolAdultAbsKg < deciGrams 75 ∧
    deciGrams 75 < grams 10 ∧
    grams 10 < noParacetamolAdultAbsKg ∧
    noParacetamolAdultAbsKg < fiParacetamolMassiveAbsKg := by
  decide

/-! ## 3. Danish Viper Bite (`hugormebid`, *Vipera berus*) — Giftlinjen / Bispebjerg / Sundhed.dk -/

inductive DkViperBiteSite where
  | headOrNeck
  | limbOrTrunk
  deriving DecidableEq, Repr, BEq

structure DkViperBiteInput where
  site : DkViperBiteSite
  isChild : Bool
  isPregnant : Bool
  isElderly : Bool
  hasChronicDisease : Bool
  hasSystemicOrAnaphylacticSymptoms : Bool
  steroidOrAntihistamineTaken : Bool
  deriving Repr

structure DkViperBiteGuidance where
  urgency : Urgency
  requiresPhysicianEvaluation : Bool
  forbidCutSuckTourniquet : Bool
  forbidPreAssessmentFoodDrinkPainkillers : Bool
  routineSteroidAgainstVenom : Bool
  deriving DecidableEq, Repr, BEq

/-- Danish viper bite triage (Giftlinjen / Bispebjerg / Sundhed.dk):
    - Head/neck bite OR systemic/anaphylactic symptoms → immediate `112` (`emergency`).
    - Children, pregnant, elderly, or chronic disease → rapid hospital care (`urgent`).
    - All other bites → physician evaluation (`advice`, never "no action needed").
    - Steroids/antihistamines are NOT routine against venom and NEVER lower urgency! -/
def triageDkViperBite (inp : DkViperBiteInput) : DkViperBiteGuidance :=
  let immediate112 := (inp.site == .headOrNeck) || inp.hasSystemicOrAnaphylacticSymptoms
  let rapidHospital := inp.isChild || inp.isPregnant || inp.isElderly || inp.hasChronicDisease
  { urgency := if immediate112 then .emergency else if rapidHospital then .urgent else .advice
    requiresPhysicianEvaluation := true
    forbidCutSuckTourniquet := true
    forbidPreAssessmentFoodDrinkPainkillers := true
    routineSteroidAgainstVenom := false }

theorem dk_viper_head_neck_or_systemic_forces_112 (inp : DkViperBiteInput)
    (h : inp.site = .headOrNeck ∨ inp.hasSystemicOrAnaphylacticSymptoms = true) :
    (triageDkViperBite inp).urgency = .emergency := by
  unfold triageDkViperBite
  dsimp only
  rcases h with h1 | h2
  · have hb : (DkViperBiteSite.headOrNeck == DkViperBiteSite.headOrNeck) = true := by decide
    simp [h1, hb]
  · simp [h2]

theorem dk_viper_always_physician_and_prohibitions (inp : DkViperBiteInput) :
    (triageDkViperBite inp).requiresPhysicianEvaluation = true ∧
    (triageDkViperBite inp).forbidCutSuckTourniquet = true ∧
    (triageDkViperBite inp).forbidPreAssessmentFoodDrinkPainkillers = true ∧
    (triageDkViperBite inp).routineSteroidAgainstVenom = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **Safety Theorem (Danish Steroid/Antihistamine Invariance)**:
    Completing the 4-Nordic invariance family (`FI` *Kyypakkaus*, `SE` cortisone, `NO` prednisolone,
    `DK` *binyrebarkhormon*): taking steroids NEVER lowers viper-bite triage urgency. -/
theorem dk_steroid_never_reduces_viper_urgency (inp : DkViperBiteInput) :
    triageDkViperBite { inp with steroidOrAntihistamineTaken := true } =
    triageDkViperBite { inp with steroidOrAntihistamineTaken := false } := rfl

/-! ## 4. Button Battery (`knapcellebatteri`) & All-4-Nordics Infant Honey Comparison -/

/-- Danish button battery protocol (Giftlinjen / Fødevarestyrelsen):
    - ALWAYS `emergency` (`112` / Giftlinjen), NEVER delay hospital transport.
    - Honey `10 mL` (2 tsk) q10 min max 6 doses (`60 mL`) ONLY IF `age ≥ 12 m`
      (Fødevarestyrelsen infant botulism ban `< 1 y`), `≤ 12 h`, no suspected tissue injury,
      able to swallow, and immediately available. -/
def triageDkButtonBattery (inp : NoButtonBatteryInput) : ButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours ≤ 12) &&
    !inp.suspectedEstablishedEsophagealInjury &&
    inp.ableToSwallow &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    allowHoneyEnRoute := honeyOk
    honeyDoseMl := if honeyOk then 10 else 0
    honeyIntervalMin := if honeyOk then 10 else 0
    honeyMaxDoses := if honeyOk then 6 else 0
    delayTransportForHoney := false
    allowOtherFoodOrDrink := false }

theorem dk_infant_under_12m_never_given_honey (inp : NoButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triageDkButtonBattery inp).urgency = .emergency ∧
    (triageDkButtonBattery inp).allowHoneyEnRoute = false := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  exact ⟨rfl, by simp [triageDkButtonBattery, hnot]⟩

/-- **Complete 4-Country Nordic Button-Battery Infant-Honey Theorem (`DK`, `NO`, `FI`, `SE`)**:
    For a 6-month-old infant 1 h post-ingestion with honey on hand, ALL 4 Nordic countries
    force `Urgency.emergency` and `delayTransportForHoney = false`; Denmark, Norway, and
    Finland strictly forbid honey `< 12 m` (infant botulism), whereas Swedish regional
    clinical guidance (VGR / Region Kronoberg) permits it due to necrosis risk. -/
theorem all_four_nordics_button_battery_comparison :
    let fiSeCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    let noDkCase : NoButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        suspectedEstablishedEsophagealInjury := false,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triageDkButtonBattery noDkCase).urgency = .emergency ∧
    (triageNoButtonBattery noDkCase).urgency = .emergency ∧
    (triageButtonBattery fiSeCase).urgency = .emergency ∧
    (triageSeButtonBattery fiSeCase).urgency = .emergency ∧
    (triageDkButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageNoButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageButtonBattery fiSeCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery fiSeCase).allowHoneyEnRoute = true := by
  decide

/-! ## 5. Lethal Danish Wild Mushrooms (`giftsvampe`, Giftlinjen / Sundhed.dk / SDU) -/

inductive DanishToxicMushroom where
  | hvidFluesvamp    -- Amanita virosa (amatoxins; 6–24 h)
  | gronFluesvamp    -- Amanita phalloides (amatoxins; 6–24 h)
  | pukletGiftslorhat -- Cortinarius rubellus (orellanine; 48–240 h = 2–10 days)
  | stenmorkel       -- Gyromitra esculenta (gyromitrin; 6–24 h)
  deriving DecidableEq, Repr, BEq

def dkMushroomLatencyHours : DanishToxicMushroom → Nat × Nat
  | .hvidFluesvamp     => (6, 24)
  | .gronFluesvamp     => (6, 24)
  | .stenmorkel        => (6, 24)
  | .pukletGiftslorhat => (48, 240)

def dkAsymptomaticRulesOutMushroom (m : DanishToxicMushroom) (hoursSinceIngestion : Nat) : Bool :=
  decide ((dkMushroomLatencyHours m).2 < hoursSinceIngestion)

def triageDkToxicMushroom (_m : DanishToxicMushroom) (hasSevereSymptoms : Bool) : Urgency :=
  if hasSevereSymptoms then .emergency else .urgent

theorem early_asymptomatic_never_excludes_danish_lethal_mushrooms :
    (∀ m : DanishToxicMushroom, dkAsymptomaticRulesOutMushroom m 4 = false) ∧
    (∀ m : DanishToxicMushroom, dkAsymptomaticRulesOutMushroom m 12 = false) ∧
    dkAsymptomaticRulesOutMushroom .pukletGiftslorhat 120 = false := by
  refine ⟨?_, ?_, by decide⟩
  · intro m; cases m <;> decide
  · intro m; cases m <;> decide

theorem dk_lethal_mushroom_always_at_least_urgent (m : DanishToxicMushroom) (sym : Bool) :
    Urgency.urgent ≤ triageDkToxicMushroom m sym := by
  unfold triageDkToxicMushroom
  cases sym <;> decide

/-! ## 6. Danish Toxic Alcohols, Iron, Ibuprofen & Salicylate Thresholds -/

/-- Danish ethanol fallback target when fomepizole is unavailable (Bispebjerg / Sundhed.dk):
    `1.0–1.3 ‰` = `22–28 mmol/L` blood ethanol. -/
def dkEthanolTargetLowMmol  : Q := mmolPerL 22
def dkEthanolTargetHighMmol : Q := mmolPerL 28

/-- Danish Iron, Ibuprofen, and Salicylate thresholds (Sundhed.dk / Lægehåndbogen):
    - Iron: `> 30 mg Fe/kg` toxic risk, `40–60 mg/kg` moderate–severe, deferoxamine `15 mg/kg/h` i.v.
    - Ibuprofen: `> 200 mg/kg` hospital evaluation in children (matches SE & NO).
    - Salicylate (ASA): `> 125 mg/kg` (or `> 8 g` adults) toxic risk (matches SE!). -/
def dkIronToxicPerKg              : Q := mgPerKg 30
def dkIbuprofenChildHospitalPerKg : Q := mgPerKg 200
def dkSalicylateToxicPerKg        : Q := mgPerKg 125
def dkSalicylateAdultAbsKg        : Q := grams 8

theorem dk_alcohol_iron_ibuprofen_salicylate_alignment :
    dkEthanolTargetLowMmol < dkEthanolTargetHighMmol ∧
    Q.equiv dkIronToxicPerKg noIronSystemicRiskPerKg ∧
    Q.equiv dkIbuprofenChildHospitalPerKg seIbuprofenHospitalThreshold ∧
    Q.equiv dkIbuprofenChildHospitalPerKg noIbuprofenChildHospitalPerKg ∧
    Q.equiv dkSalicylateToxicPerKg seSalicylateToxicPerKg ∧
    Q.equiv dkSalicylateAdultAbsKg seSalicylateAdultAbsKg ∧
    dkSalicylateToxicPerKg < mgPerKg 150 := by
  decide

/-! ## 7. Danish Clause-Bounded Negation Safety (`stadig` / `stadigvæk` / `endnu` = "still") -/

/-- Danish direct negators (normalized ASCII: `æ→ae`, `ø→o`, `å→a`),
    plus correlative `"hverken ... eller"`. Crucially, `"stadig"`, `"stadigvaek"`,
    and `"endnu"` ("still") are NEVER negators! -/
def danishDirectNegators : List String :=
  [ "ikke", "aldrig", "ingen", "intet", "uden", "hverken" ]

def checkDanishNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let idx := prefixTokens.length - distance
    let token := prefixTokens[idx]'(by omega)
    if token ∈ danishDirectNegators then
      some token
    else if token == "eller" && distance ≤ 2 then
      if "hverken" ∈ prefixTokens.take idx then some token else none
    else none
  else none

def danishNegatorInClause (prefixTokens : List String) : Option String :=
  match checkDanishNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkDanishNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkDanishNegatorAt prefixTokens 3

/-- Safety theorem: Danish `"stadig"` ("still") NEVER negates a red flag. -/
theorem danish_stadig_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ danishDirectNegators ∧ t ≠ "eller") :
    danishNegatorInClause (xs ++ ["stadig"]) = none := by
  have h1 : checkDanishNegatorAt (xs ++ ["stadig"]) 1 = none := by
    unfold checkDanishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["stadig"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["stadig"])[(xs ++ ["stadig"]).length - 1] = "stadig" := by
      simp [List.getElem_append_right]
    have hnd : "stadig" ∉ danishDirectNegators := by decide
    have hne : ("stadig" == "eller") = false := by decide
    simp only [hget, hnd, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkDanishNegatorAt (xs ++ ["stadig"]) d = none := by
    intro d hd
    unfold checkDanishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["stadig"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["stadig"])[(xs ++ ["stadig"]).length - d] =
          xs[(xs ++ ["stadig"]).length - d] := List.getElem_append_left hlt
      have ⟨hnd, hne⟩ := hNoNeg _ (List.getElem_mem hlt)
      have hbeq : (xs[(xs ++ ["stadig"]).length - d] == "eller") = false :=
        beq_false_of_ne hne
      simp only [hget, hnd, hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · rfl
  simp [danishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete Danish adversarial examples:
    - `"Han er stadig [bevidstløs]"` → NOT negated (stays emergency!)
    - `"Hun har endnu [vejrtrækningsbesvær]"` → NOT negated (stays emergency!)
    - `"Han er ikke [bevidstløs]"` → negated by `"ikke"`
    - `"Hverken kramper eller [bevidstløs]"` → negated by correlative `"hverken ... eller"` -/
theorem danish_negation_examples :
    danishNegatorInClause ["han", "er", "stadig"] = none ∧
    danishNegatorInClause ["hun", "har", "endnu"] = none ∧
    danishNegatorInClause ["han", "er", "ikke"] = some "ikke" ∧
    danishNegatorInClause ["hverken", "kramper", "eller"] = some "eller" := by
  decide

end ToxRules.Denmark
