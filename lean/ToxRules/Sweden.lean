import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.BodyMass
import ToxRules.DoseAssessment
import ToxRules.Finland

/-!
# Swedish Clinical Emergency Toxicology Rules (`SE` — Giftinformationscentralen / Läkemedelsverket / 1177)

Formalizes the clinical emergency toxicology rules used in Sweden, sourced from:
- **Giftinformationscentralen (GIC)** (`giftinformation.se`, Swedish Poisons Information Centre
  at Läkemedelsverket): urgent cases via **`112`** ("Ring genast 112 och begär
  Giftinformationscentralen"), less urgent **`010-456 67 00`** / `+46 10 456 67 00` (24/7).
- **1177 Vårdguiden** (`1177.se`), **Läkemedelsverket**, **ePed**, **Västra Götalandsregionen (VGR)**,
  **Region Kronoberg**, **Kunskapsstöd för vårdgivare**, and **Karolinska Institutet (NASP)**.

Modules formalized here:
1. **Activated charcoal (`medicinskt kol`) & lay emesis**: GIC / ePed dosing (`10 g` fixed for
   small children `1 month – 10 years`; `25–50 g` for adults & children `> 10 years`; `< 1 month`
   excluded from fixed dosing), contraindications (corrosives, petroleum products, impaired
   consciousness/unprotected airway), ineffectiveness (iron, lithium, potassium, alcohols),
   and mandatory GIC consultation before lay use.
2. **Paracetamol (`paracetamol`)**: GIC thresholds (`> 150 mg/kg` or `≥ 10 g` for adults &
   children `> 6 y`; `> 200 mg/kg` for `< 6 y`), GIC SI molar nomogram (`1000 µmol/L` @ 4 h,
   `700 µmol/L` @ 6 h, `500 µmol/L` @ 8 h, `350 µmol/L` @ 10 h; massive alert `> 2000 µmol/L`
   @ 4 h), extended-release (`depotpreparat`) & uncertain-time empirical *a conto* NAC rule,
   and proof that DACH-conservative `140 mg/kg` / `7.5 g` are strictly conservative for Sweden.
3. **Viper bite (`huggormsbett`, *Vipera berus*)**: Mandatory hospital observation for ALL bites
   (children typically `≥ 24 h`), immediate `112` for children, pregnant women, head/neck/**trunk**
   (*bål*) bites, or systemic symptoms; NO routine cortisone/antihistamine (poisoning, not allergy;
   cortisone never lowers triage urgency); strict ban on cutting, sucking, tourniquet (*stasband*),
   or ice (*is*).
4. **Button battery (`knappcellsbatteri`) & honey (`honung`)**: Always `emergency` (`112` + GIC);
   explicitly formalizes the documented clinical policy divergence between Sweden (VGR / Region
   Kronoberg: acute esophageal necrosis risk outweighs infant botulism `< 12 m`) and Finland
   (HUS: honey strictly forbidden `< 12 m`).
5. **Lethal Swedish wild mushrooms (`giftsvampar`)**: *Vit flugsvamp* (*Amanita virosa*),
   *Lömsk flugsvamp* (*Amanita phalloides*), *Gifthätting* (*Galerina marginata*), *Toppig
   giftspindling* (*Cortinarius rubellus*), and *Stenmurkla* (*Gyromitra esculenta*) — proving
   early asymptomatic presentation NEVER rules out cell-damaging mushroom poisoning.
6. **Toxic alcohols (`metanol`, `etylenglykol`), GIC `1.25 × S-etanol` osmolal gap formula,
   Iron (`järn`), Ibuprofen, and Salicylate (`ASA`)**: Proves exact comparison of Sweden's
   `1.25 × S-etanol` formula against standard `1.0 × ethanol`, fomepizole `15 mg/kg` first-line
   immediate start without waiting for labs, GIC dialysis criteria (`BE < -15`, organ/CNS
   toxicity, high levels), iron (`30 / 60 mg Fe/kg`), ibuprofen (`200 mg/kg`), and Nordic
   salicylate (`> 125 mg/kg` / `> 8 g`, dialysis `> 7.2 mmol/L`).
7. **Swedish clause-bounded negation safety**: `"fortfarande"`, `"ännu"` (`annu`), and `"kvar"`
   ("still") NEVER negate a red flag, while `"inte"`, `"ej"`, `"aldrig"`, `"ingen"`, `"utan"`,
   and correlative `"varken ... eller"` negate within the same clause.
-/

namespace ToxRules.Sweden

open ToxRules.DoseAssessment
open ToxRules.Finland

/-! ## 1. Activated Charcoal (`medicinskt kol`) — GIC & ePed Rules -/

/-- Substance class for Swedish activated charcoal assessment (GIC / ePed). -/
inductive SeCharcoalSubstanceClass where
  | adsorbableSubstance
  | corrosive                 -- Frätande ämnen (starka syror/baser): CONTRAINDICATED
  | petroleumProduct          -- Lampolja, bensin, fotogen: CONTRAINDICATED (aspiration)
  | metalOrElectrolyte        -- Järn, litium, kalium: INEFFECTIVE (binds poorly/not at all)
  | alcohol                   -- Etanol, metanol, etylenglykol: INEFFECTIVE
  deriving DecidableEq, Repr, BEq

structure SeCharcoalContext where
  substanceClass : SeCharcoalSubstanceClass
  impairedConsciousnessOrUnprotectedAirway : Bool
  gicOrPhysicianConsulted : Bool
  deriving Repr

inductive SeCharcoalDecision where
  | contraindicated
  | ineffectiveDoNotGive
  | consultGicFirst
  | considerUnderGuidance
  deriving DecidableEq, Repr, BEq

def decideSeActivatedCharcoal (ctx : SeCharcoalContext) : SeCharcoalDecision :=
  if ctx.impairedConsciousnessOrUnprotectedAirway then
    .contraindicated
  else
    match ctx.substanceClass with
    | .corrosive | .petroleumProduct => .contraindicated
    | .metalOrElectrolyte | .alcohol => .ineffectiveDoNotGive
    | .adsorbableSubstance =>
      if ctx.gicOrPhysicianConsulted then .considerUnderGuidance else .consultGicFirst

/-- Safety theorems: Swedish GIC contraindications and mandatory consultation before lay use. -/
theorem se_charcoal_never_for_corrosives (ctx : SeCharcoalContext)
    (h : ctx.substanceClass = .corrosive) :
    decideSeActivatedCharcoal ctx = .contraindicated := by
  unfold decideSeActivatedCharcoal
  split
  · rfl
  · simp [h]

theorem se_charcoal_never_for_petroleum (ctx : SeCharcoalContext)
    (h : ctx.substanceClass = .petroleumProduct) :
    decideSeActivatedCharcoal ctx = .contraindicated := by
  unfold decideSeActivatedCharcoal
  split
  · rfl
  · simp [h]

theorem se_charcoal_never_with_unprotected_airway (ctx : SeCharcoalContext)
    (h : ctx.impairedConsciousnessOrUnprotectedAirway = true) :
    decideSeActivatedCharcoal ctx = .contraindicated := by
  simp [decideSeActivatedCharcoal, h]

theorem se_charcoal_never_recommended_for_metals_or_alcohols (ctx : SeCharcoalContext)
    (h : ctx.substanceClass = .metalOrElectrolyte ∨ ctx.substanceClass = .alcohol) :
    decideSeActivatedCharcoal ctx ≠ .considerUnderGuidance := by
  unfold decideSeActivatedCharcoal
  split
  · decide
  · rcases h with h1 | h2
    · simp [h1]
    · simp [h2]

theorem se_charcoal_lay_never_unsupervised (ctx : SeCharcoalContext)
    (hNoConsult : ctx.gicOrPhysicianConsulted = false) :
    decideSeActivatedCharcoal ctx ≠ .considerUnderGuidance := by
  unfold decideSeActivatedCharcoal
  split
  · decide
  · cases ctx.substanceClass <;> simp [hNoConsult]

/-- Swedish GIC / ePed initial activated charcoal dose interval (in kg):
    - Neonates `< 1 month`: `none` (requires individual specialist GIC guidance)
    - Small children `1 month – 10 years` (`1 ≤ ageMonths ≤ 120`): fixed `10 g` (`[10 g, 10 g]`)
    - Adults & children `> 10 years` (`ageMonths > 120`): `[25 g, 50 g]` -/
def seCharcoalInitialDoseKg (ageMonths : Nat) : Option ClosedInterval :=
  if ageMonths < 1 then
    none
  else if ageMonths ≤ 120 then
    some (ClosedInterval.point (grams 10))
  else
    some ⟨grams 25, grams 50, by decide⟩

theorem se_charcoal_dosing_checkpoints :
    (seCharcoalInitialDoseKg 0).isNone = true ∧
    (match seCharcoalInitialDoseKg 36 with
     | some r => Q.equiv r.low (grams 10) ∧ Q.equiv r.high (grams 10)
     | none => False) ∧
    (match seCharcoalInitialDoseKg 240 with
     | some r => Q.equiv r.low (grams 25) ∧ Q.equiv r.high (grams 50)
     | none => False) := by
  refine ⟨rfl, ?_, ?_⟩
  · change Q.equiv (grams 10) (grams 10) ∧ Q.equiv (grams 10) (grams 10); decide
  · change Q.equiv (grams 25) (grams 25) ∧ Q.equiv (grams 50) (grams 50); decide

/-! ## 2. Swedish Paracetamol Rules, GIC SI Molar Nomogram (`µmol/L`), and Depot Rule -/

/-- GIC ingested paracetamol toxic thresholds:
    - Adults & children `> 6 years`: `> 150 mg/kg` OR `≥ 10 g` (whichever is lower)
    - Children `< 6 years`: `> 200 mg/kg` -/
def seParacetamolAdultPerKg : Q := mgPerKg 150
def seParacetamolChildUnder6PerKg : Q := mgPerKg 200
def seParacetamolAdultAbsKg : Q := grams 10

/-- Whether a single acute immediate-release paracetamol ingestion exceeds Sweden's GIC
    toxic dose threshold. Unknown age (`none`) uses the stricter adult rule (`> 150 mg/kg`
    or `≥ 10 g`) — worst-case propagation. -/
def seParacetamolExceedsToxicDose
    (worstCaseDosePerKg worstCaseMassKg : Q) (ageYears : Option Nat) : Bool :=
  match ageYears with
  | some y =>
    if y < 6 then
      decide (seParacetamolChildUnder6PerKg < worstCaseDosePerKg)
    else
      decide (seParacetamolAdultPerKg < worstCaseDosePerKg) ||
      decide (seParacetamolAdultAbsKg ≤ worstCaseMassKg)
  | none =>
    decide (seParacetamolAdultPerKg < worstCaseDosePerKg) ||
    decide (seParacetamolAdultAbsKg ≤ worstCaseMassKg)

/-- Safety theorem: Unknown age (`none`) triggers Sweden's toxic-dose threshold whenever
    ANY known age triggers it. -/
theorem se_paracetamol_unknown_age_worst_case
    (dosePerKg massKg : Q) (y : Nat)
    (h : seParacetamolExceedsToxicDose dosePerKg massKg (some y) = true) :
    seParacetamolExceedsToxicDose dosePerKg massKg none = true := by
  unfold seParacetamolExceedsToxicDose at h ⊢
  dsimp only at h
  split at h
  · simp only [decide_eq_true_eq] at h
    have hlt : seParacetamolAdultPerKg < seParacetamolChildUnder6PerKg := by decide
    have hgt : seParacetamolAdultPerKg < dosePerKg := Q.lt_of_lt_of_le hlt (Q.le_of_lt h)
    simp [hgt]
  · exact h

/-- Cross-jurisdiction safety theorem: Our repository's DACH-conservative paracetamol thresholds
    (`140 mg/kg`, `7.5 g`) are strictly conservative (`≤`) with respect to Sweden's GIC thresholds
    (`150 mg/kg` adults / `200 mg/kg` children `< 6 y`, `10 g` absolute). -/
theorem dach_paracetamol_conservative_for_sweden :
    mgPerKg 140 ≤ seParacetamolAdultPerKg ∧
    seParacetamolAdultPerKg < seParacetamolChildUnder6PerKg ∧
    deciGrams 75 ≤ seParacetamolAdultAbsKg := by
  decide

/-- GIC Swedish paracetamol nomogram checkpoints (`µmol/L`, VGR / GIC):
    - `4 h`: `1000 µmol/L` (massive-overdose GIC contact alert: `> 2000 µmol/L`)
    - `6 h`: `700 µmol/L`
    - `8 h`: `500 µmol/L`
    - `10 h`: `350 µmol/L` -/
def seGicNomogram4h  : Q := umolPerL 1000
def seGicNomogram6h  : Q := umolPerL 700
def seGicNomogram8h  : Q := umolPerL 500
def seGicNomogram10h : Q := umolPerL 350
def seGicMassiveAlert4h : Q := umolPerL 2000

/-- Exact mathematical properties of the Swedish GIC nomogram checkpoints:
    - Strictly decreasing with time: `1000 > 700 > 500 > 350`
    - Exact 4-hour half-life pairs: `8 h = (4 h) / 2` (`500 = 1000 / 2`) and
      `10 h = (6 h) / 2` (`350 = 700 / 2`)
    - Exact molar alignment: `150 mg/L` (`≈ 992.3 µmol/L`) is strictly below `1000 µmol/L`
    - Massive 4 h alert `2000 µmol/L = 2 × 1000 µmol/L` -/
theorem se_gic_nomogram_properties :
    seGicNomogram10h < seGicNomogram8h ∧
    seGicNomogram8h < seGicNomogram6h ∧
    seGicNomogram6h < seGicNomogram4h ∧
    seGicNomogram4h < seGicMassiveAlert4h ∧
    Q.equiv (Q.ofNat 2 * seGicNomogram8h) seGicNomogram4h ∧
    Q.equiv (Q.ofNat 2 * seGicNomogram10h) seGicNomogram6h ∧
    Q.equiv (Q.ofNat 2 * seGicNomogram4h) seGicMassiveAlert4h ∧
    massToMolar (mgPerL 150) paracetamolMolarMass (by decide) < seGicNomogram4h := by
  decide

/-- Formulation & timing applicability for the Swedish paracetamol nomogram (GIC):
    Extended-release (`depotpreparat`, e.g. Alvedon 665 mg), repeated/staggered ingestions,
    or uncertain ingestion time CANNOT be cleared by a single nomogram point — empirical
    *a conto* acetylcysteine and GIC consultation are required. -/
inductive ParacetamolIngestionKind where
  | singleImmediateReleaseKnownTime
  | extendedReleaseDepot
  | repeatedOrStaggered
  | uncertainIngestionTime
  deriving DecidableEq, Repr, BEq

inductive SeNomogramApplicability where
  | applicable
  | invalidStartEmpiricalNacAndConsultGic
  deriving DecidableEq, Repr, BEq

def seParacetamolNomogramApplicability
    (kind : ParacetamolIngestionKind) (hoursSinceIngestion : Nat) : SeNomogramApplicability :=
  match kind with
  | .singleImmediateReleaseKnownTime =>
    if 4 ≤ hoursSinceIngestion && hoursSinceIngestion ≤ 24 then
      .applicable
    else
      .invalidStartEmpiricalNacAndConsultGic
  | .extendedReleaseDepot | .repeatedOrStaggered | .uncertainIngestionTime =>
    .invalidStartEmpiricalNacAndConsultGic

theorem se_depot_and_uncertain_never_cleared_by_nomogram (h : Nat) :
    seParacetamolNomogramApplicability .extendedReleaseDepot h = .invalidStartEmpiricalNacAndConsultGic ∧
    seParacetamolNomogramApplicability .repeatedOrStaggered h = .invalidStartEmpiricalNacAndConsultGic ∧
    seParacetamolNomogramApplicability .uncertainIngestionTime h = .invalidStartEmpiricalNacAndConsultGic :=
  ⟨rfl, rfl, rfl⟩

/-! ## 3. Swedish Viper Bite (`huggormsbett`, *Vipera berus*) — GIC & 1177 Rules -/

/-- Anatomical site for Swedish viper bite triage (GIC: head, neck, AND trunk are highest-risk!). -/
inductive SeViperBiteSite where
  | headOrNeck
  | trunk        -- Bål (explicitly grouped with head/neck in Swedish GIC guidance)
  | limb
  deriving DecidableEq, Repr, BEq

structure SeViperBiteInput where
  site : SeViperBiteSite
  isChild : Bool
  isPregnant : Bool
  hasSystemicOrSevereSymptoms : Bool
  cortisoneOrAntihistamineTaken : Bool
  deriving Repr

structure SeViperBiteGuidance where
  urgency : Urgency
  requiresHospitalObservation : Bool
  childMinObservationHours : Nat
  routineCortisoneRecommended : Bool
  forbidCutSuckTourniquetOrIce : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact Swedish viper bite triage rule (GIC / 1177):
    - ALL suspected or confirmed bites require hospital observation (children ≥ 24 h).
    - Children, pregnant women, bites to head/neck/trunk, or systemic symptoms force `emergency` (`112`).
    - Cortisone / antihistamines are NOT routine (poisoning, not allergy) and NEVER lower urgency.
    - Cutting, sucking, tourniquet (*stasband*), and ice (*is*) are ALWAYS forbidden. -/
def triageSeViperBite (inp : SeViperBiteInput) : SeViperBiteGuidance :=
  let highRisk :=
    (inp.site == .headOrNeck) || (inp.site == .trunk) ||
    inp.isChild || inp.isPregnant || inp.hasSystemicOrSevereSymptoms
  { urgency := if highRisk then .emergency else .urgent
    requiresHospitalObservation := true
    childMinObservationHours := if inp.isChild then 24 else 0
    routineCortisoneRecommended := false
    forbidCutSuckTourniquetOrIce := true }

theorem se_viper_bite_always_hospital (inp : SeViperBiteInput) :
    Urgency.urgent ≤ (triageSeViperBite inp).urgency ∧
    (triageSeViperBite inp).requiresHospitalObservation = true ∧
    (triageSeViperBite inp).routineCortisoneRecommended = false ∧
    (triageSeViperBite inp).forbidCutSuckTourniquetOrIce = true := by
  unfold triageSeViperBite
  dsimp only
  split <;> exact ⟨by decide, rfl, rfl, rfl⟩

theorem se_viper_bite_high_risk_forces_112 (inp : SeViperBiteInput)
    (h : inp.site = .headOrNeck ∨ inp.site = .trunk ∨ inp.isChild = true ∨
         inp.isPregnant = true ∨ inp.hasSystemicOrSevereSymptoms = true) :
    (triageSeViperBite inp).urgency = .emergency := by
  unfold triageSeViperBite
  dsimp only
  rcases h with h1 | h2 | h3 | h4 | h5
  · have hb : (SeViperBiteSite.headOrNeck == SeViperBiteSite.headOrNeck) = true := by decide
    simp [h1, hb]
  · have hb : (SeViperBiteSite.trunk == SeViperBiteSite.trunk) = true := by decide
    simp [h2, hb]
  · simp [h3]
  · simp [h4]
  · simp [h5]

/-- **Safety Theorem (Cortisone Invariance in Sweden)**:
    Taking cortisone or antihistamines NEVER lowers viper-bite triage urgency or removes
    the need for hospital observation / antiserum assessment. -/
theorem se_cortisone_never_reduces_viper_urgency (inp : SeViperBiteInput) :
    triageSeViperBite { inp with cortisoneOrAntihistamineTaken := true } =
    triageSeViperBite { inp with cortisoneOrAntihistamineTaken := false } := rfl

/-! ## 4. Button Battery (`knappcellsbatteri`) & Explicit FI vs. SE Infant Honey Policy Comparison -/

/-- Swedish regional clinical guidance (VGR / Region Kronoberg, citing life-threatening
    esophageal necrosis risk within hours): always `emergency` (`112` + GIC); liquid honey
    `10 mL` (2 tsk) every `10 min` en route if `< 12 h`, able to swallow, immediately
    available, NEVER delaying transport — with acute necrosis risk judged to outweigh
    infant botulism `< 12 months` (contrasting with Finland's strict `< 12 m` exclusion). -/
def triageSeButtonBattery (inp : ButtonBatteryInput) : ButtonBatteryGuidance :=
  let honeyOk :=
    decide (inp.timeSinceIngestionHours < 12) &&
    inp.ableToSwallow &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    allowHoneyEnRoute := honeyOk
    honeyDoseMl := if honeyOk then 10 else 0
    honeyIntervalMin := if honeyOk then 10 else 0
    honeyMaxDoses := if honeyOk then 6 else 0
    delayTransportForHoney := false
    allowOtherFoodOrDrink := false }

theorem se_button_battery_always_emergency (inp : ButtonBatteryInput) :
    (triageSeButtonBattery inp).urgency = .emergency ∧
    (triageSeButtonBattery inp).delayTransportForHoney = false := ⟨rfl, rfl⟩

/-- **Cross-Nordic Policy Comparison Theorem**:
    Makes the documented FI vs. SE button-battery infant-honey divergence machine-checked:
    for a 6-month-old infant 1 h post-ingestion with honey on hand, BOTH countries mandate
    `Urgency.emergency` and `delayTransportForHoney = false`, while Finland forbids honey
    (`allowHoneyEnRoute = false`) and Swedish regional clinical guidance permits it
    (`allowHoneyEnRoute = true`). -/
theorem se_vs_fi_button_battery_infant_honey_divergence :
    let infantCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triageButtonBattery infantCase).urgency = .emergency ∧
    (triageSeButtonBattery infantCase).urgency = .emergency ∧
    (triageButtonBattery infantCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery infantCase).allowHoneyEnRoute = true := by
  decide

/-! ## 5. Swedish Lethal Wild Mushrooms (`giftsvampar`, GIC / Läkemedelsverket) -/

inductive SwedishToxicMushroom where
  | vitFlugsvamp       -- Amanita virosa (amatoxins; 8–24 h)
  | lomskFlugsvamp     -- Amanita phalloides (amatoxins; 8–24 h)
  | gifthatting        -- Galerina marginata (amatoxins; 8–24 h)
  | toppigGiftspindling -- Cortinarius rubellus (orellanine; 48–168 h = 2–7 days)
  | stenmurkla         -- Gyromitra esculenta (gyromitrin; 5–24 h)
  deriving DecidableEq, Repr, BEq

def seMushroomLatencyHours : SwedishToxicMushroom → Nat × Nat
  | .stenmurkla          => (5, 24)
  | .vitFlugsvamp        => (8, 24)
  | .lomskFlugsvamp      => (8, 24)
  | .gifthatting         => (8, 24)
  | .toppigGiftspindling => (48, 168)

def seAsymptomaticRulesOutMushroom (m : SwedishToxicMushroom) (hoursSinceIngestion : Nat) : Bool :=
  decide ((seMushroomLatencyHours m).2 < hoursSinceIngestion)

def triageSeToxicMushroom (_m : SwedishToxicMushroom) (hasSevereSymptoms : Bool) : Urgency :=
  if hasSevereSymptoms then .emergency else .urgent

theorem early_asymptomatic_never_excludes_swedish_lethal_mushrooms :
    (∀ m : SwedishToxicMushroom, seAsymptomaticRulesOutMushroom m 4 = false) ∧
    (∀ m : SwedishToxicMushroom, seAsymptomaticRulesOutMushroom m 12 = false) ∧
    seAsymptomaticRulesOutMushroom .toppigGiftspindling 96 = false := by
  refine ⟨?_, ?_, by decide⟩
  · intro m; cases m <;> decide
  · intro m; cases m <;> decide

theorem se_lethal_mushroom_always_at_least_urgent (m : SwedishToxicMushroom) (sym : Bool) :
    Urgency.urgent ≤ triageSeToxicMushroom m sym := by
  unfold triageSeToxicMushroom
  cases sym <;> decide

/-! ## 6. Swedish Toxic Alcohols, `1.25 × S-etanol` Osmolal Gap, Iron, Ibuprofen & Salicylate -/

/-- GIC Swedish calculated osmolality (`giftinformation.se`):
    `2 * [Na+] + [B-glukos] + [S-urea] + 1.25 * [S-etanol]` (in `mmol/L`),
    accounting for ethanol's non-ideal osmotic contribution (`1.25 = 5/4`). -/
def seEthanolOsmoticCoeff : Q := ⟨5, 4, by omega⟩

def seCalculatedOsmolality (sodium glucose urea ethanol : Q) : Q :=
  Q.ofNat 2 * sodium + glucose + urea + seEthanolOsmoticCoeff * ethanol

def seOsmolalGap (measuredOsmolality sodium glucose urea ethanol : Q) : Q :=
  measuredOsmolality - seCalculatedOsmolality sodium glucose urea ethanol

/-- GIC early strong osmolal-gap indicator for toxic alcohol: `> 20 mmol/L` (`20–25 mmol/L`). -/
def seOsmolalGapToxicAlcoholIndicator : Q := mmolPerL 20

/-- Exact rational theorem: Whenever `ethanol > 0`, Sweden's `1.25 × ethanol` coefficient
    exceeds the standard `1.0 × ethanol` term, reducing false-positive osmolal gaps in
    ethanol-intoxicated patients. -/
theorem se_ethanol_coeff_gt_one : (1 : Q) < seEthanolOsmoticCoeff := by decide

/-- Concrete GIC osmolal gap checkpoint:
    `Na = 140`, `glucose = 5`, `urea = 5`, `ethanol = 40 mmol/L` (≈ 1.84 g/L):
    standard formula gives `330 mmol/L`, GIC `1.25 × ethanol` gives `340 mmol/L` (`+10 mmol/L`). -/
theorem se_osmolal_gap_ethanol_correction_example :
    Q.equiv (calculatedOsmolality 140 5 5 40) 330 ∧
    Q.equiv (seCalculatedOsmolality 140 5 5 40) 340 ∧
    Q.equiv (seOsmolalGap 370 140 5 5 40) 30 ∧
    seOsmolalGapToxicAlcoholIndicator < seOsmolalGap 370 140 5 5 40 := by
  decide

/-- Swedish GIC toxic alcohol thresholds (GIC / Internetmedicin / Akutsjukvård):
    - Fomepizole loading dose: `15 mg/kg` i.v. (first-line; start immediately on suspicion)
    - Severe acidosis haemodialysis criterion: `BE < -15` (`baseExcess < -15 mmol/L`)
    - High-concentration haemodialysis: methanol `> 15–20 mmol/L`, ethylene glycol `> 20 mmol/L` -/
def seFomepizoleLoadingPerKg : Q := mgPerKg 15
def seDialysisBaseExcessThreshold : Int := -15
def seMethanolDialysisLowerMmol : Q := mmolPerL 15
def seEthyleneGlycolDialysisMmol : Q := mmolPerL 20

structure SeToxicAlcoholInput where
  suspectedToxicIntake : Bool
  baseExcessMmol : Option Int
  visualRenalOrCnsImpairment : Bool
  serumMethanolMmol : Option Q
  serumEthyleneGlycolMmol : Option Q
  deriving Repr

def seRequiresFomepizole (inp : SeToxicAlcoholInput) : Bool :=
  inp.suspectedToxicIntake ||
  inp.visualRenalOrCnsImpairment ||
  (match inp.baseExcessMmol with | some be => decide (be < seDialysisBaseExcessThreshold) | none => false)

def seRequiresHemodialysis (inp : SeToxicAlcoholInput) : Bool :=
  inp.visualRenalOrCnsImpairment ||
  (match inp.baseExcessMmol with | some be => decide (be < seDialysisBaseExcessThreshold) | none => false) ||
  (match inp.serumMethanolMmol with | some c => decide (seMethanolDialysisLowerMmol < c) | none => false) ||
  (match inp.serumEthyleneGlycolMmol with | some c => decide (seEthyleneGlycolDialysisMmol < c) | none => false)

theorem se_fomepizole_starts_without_waiting_for_lab (inp : SeToxicAlcoholInput)
    (hSusp : inp.suspectedToxicIntake = true) :
    seRequiresFomepizole inp = true := by
  simp [seRequiresFomepizole, hSusp]

/-- Swedish GIC iron (`järn`) elemental dose bands: `< 30`, `30–60`, `> 60 mg Fe/kg`. -/
def seIronBands : List DoseBand :=
  [ { id := "none_or_mild", upper := some (mgPerKg 30) }
  , { id := "moderate", upper := some (mgPerKg 60) }
  , { id := "severe", upper := none } ]

/-- Swedish GIC ibuprofen hospital-evaluation threshold: `> 200 mg/kg`. -/
def seIbuprofenHospitalThreshold : Q := mgPerKg 200

/-- Nordic / Swedish salicylate (ASA) thresholds:
    - Toxic risk: `> 125 mg/kg` (or `> 8 g` adults)
    - Haemodialysis: `S-salicylat > 7.2 mmol/L` (7.0–7.2 mmol/L; matches Swiss EXTRIP 7.2 mmol/L) -/
def seSalicylateToxicPerKg : Q := mgPerKg 125
def seSalicylateAdultAbsKg : Q := grams 8
def seSalicylateDialysisMmol : Q := deciMmolPerL 72  -- 7.2 mmol/L

/-- **Cross-European Threshold Ordering Theorem (DACH vs. FI vs. SE)**:
    1. Iron: Core/FI/CH `20 mg/kg ≤ SE 30 mg/kg`, and all agree on `60 mg/kg` severe!
    2. Ibuprofen: Finland `80 mg/kg < Sweden 200 mg/kg` hospital threshold.
    3. Salicylate (ASA): German pediatric label `100 mg/kg < Nordic/SE 125 mg/kg < Temple/AACT 150 mg/kg`,
       and AACT `6.5 g < SE adult 8 g`. -/
theorem cross_european_threshold_ordering :
    mgPerKg 20 < mgPerKg 30 ∧
    mgPerKg 30 < mgPerKg 60 ∧
    fiIbuprofenOverdoseSymptomLower < seIbuprofenHospitalThreshold ∧
    mgPerKg 100 < seSalicylateToxicPerKg ∧
    seSalicylateToxicPerKg < mgPerKg 150 ∧
    deciGrams 65 < seSalicylateAdultAbsKg := by
  decide

/-! ## 7. Swedish Clause-Bounded Negation Safety (`fortfarande` / `ännu` / `kvar` = "still") -/

/-- Swedish verb & determiner negators (normalized ASCII: `ä→a`, `ö→o`, `å→a`),
    plus correlative `"varken ... eller"`. Crucially, `"fortfarande"`, `"annu"` (*ännu*),
    and `"kvar"` ("still") are NEVER negators! -/
def swedishDirectNegators : List String :=
  [ "inte", "ej", "aldrig", "ingen", "inga", "inget", "utan", "varken" ]

def checkSwedishNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let idx := prefixTokens.length - distance
    let token := prefixTokens[idx]'(by omega)
    if token ∈ swedishDirectNegators then
      some token
    else if token == "eller" && distance ≤ 2 then
      if "varken" ∈ prefixTokens.take idx then some token else none
    else none
  else none

def swedishNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSwedishNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSwedishNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSwedishNegatorAt prefixTokens 3

/-- Safety theorem: Swedish `"fortfarande"` ("still") NEVER negates a red flag. -/
theorem swedish_fortfarande_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ swedishDirectNegators ∧ t ≠ "eller") :
    swedishNegatorInClause (xs ++ ["fortfarande"]) = none := by
  have h1 : checkSwedishNegatorAt (xs ++ ["fortfarande"]) 1 = none := by
    unfold checkSwedishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["fortfarande"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["fortfarande"])[(xs ++ ["fortfarande"]).length - 1] = "fortfarande" := by
      simp [List.getElem_append_right]
    have hnd : "fortfarande" ∉ swedishDirectNegators := by decide
    have hne : ("fortfarande" == "eller") = false := by decide
    simp only [hget, hnd, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSwedishNegatorAt (xs ++ ["fortfarande"]) d = none := by
    intro d hd
    unfold checkSwedishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["fortfarande"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["fortfarande"])[(xs ++ ["fortfarande"]).length - d] =
          xs[(xs ++ ["fortfarande"]).length - d] := List.getElem_append_left hlt
      have ⟨hnd, hne⟩ := hNoNeg _ (List.getElem_mem hlt)
      have hbeq : (xs[(xs ++ ["fortfarande"]).length - d] == "eller") = false :=
        beq_false_of_ne hne
      simp only [hget, hnd, hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · rfl
  simp [swedishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete Swedish adversarial examples:
    - `"Han är fortfarande [medvetslös]"` → NOT negated (stays emergency!)
    - `"Hon har ännu [andnöd]"` → NOT negated (stays emergency!)
    - `"Han är inte [medvetslös]"` → negated by `"inte"`
    - `"Varken kramp eller [medvetslös]"` → negated by correlative `"varken ... eller"` -/
theorem swedish_negation_examples :
    swedishNegatorInClause ["han", "ar", "fortfarande"] = none ∧
    swedishNegatorInClause ["hon", "har", "annu"] = none ∧
    swedishNegatorInClause ["han", "ar", "inte"] = some "inte" ∧
    swedishNegatorInClause ["varken", "kramp", "eller"] = some "eller" := by
  decide

end ToxRules.Sweden
