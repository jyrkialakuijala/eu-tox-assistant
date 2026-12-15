import ToxRules.Basic
import ToxRules.BodyMass

/-!
# Quantitative Dose Assessment, Rumack–Matthew Nomogram, Lab Gaps, and PSS

Formalizes the clinical toxicology decision rules in `science/dose_assessment.js` and
`data/toxicology_reference.json` using exact rational arithmetic `Q`:

1. **Generic worst-case interval dose banding**: Proves monotonicity of `bandIndexOfDose`
   and soundness of interval propagation (`bestCaseBand ≤ trueBand ≤ worstCaseBand`).
2. **Unknown-age worst-case referral invariant**: Proves that evaluating with `age = none`
   triggers absolute-mass referral whenever ANY known age would trigger it.
3. **Substance rules**: Paracetamol (DACH 140 mg/kg + 7.5 g adult / 10 g ≥6y), Iron
   (fumarate/sulfate/gluconate elemental fractions; 20/40/60 mg/kg), Acetylsalicylic acid
   (150/300/500 mg/kg + 6.5 g, plus explicit DACH pediatric 100 mg/kg warning comparison).
4. **Rumack–Matthew Paracetamol Nomogram**: `[4 h, 24 h]` validity window, UK 15 h
   extrapolation flag, exact dominance `treatment_100 < treatment_150 < original_200`,
   and exact boundary checkpoints.
5. **Laboratory formulas & Toxic alcohols**: Osmolal gap, anion gap, and methanol/ethylene
   glycol thresholds (`20 mg/dL = 200 mg/L` treatment, `500 mg/L` haemodialysis).
6. **Poisoning Severity Score (Persson et al. 1998)**: All 12 organ systems, exact
   maximum over `0..4`, monotonicity, and fatality characterization.
-/

namespace ToxRules.DoseAssessment

open ToxRules.BodyMass

/-! ## Exact Coherent SI Unit Constructors -/

/-- `n` mg/kg as dimensionless mass ratio `kg/kg = n / 10^6`. -/
def mgPerKg (n : Nat) : Q := ⟨n, 1000000, by omega⟩

/-- `n` mg/L as `kg/m³ = n / 1000`. -/
def mgPerL (n : Nat) : Q := ⟨n, 1000, by omega⟩

/-- `n` mg/dL as `kg/m³ = n / 100`. -/
def mgPerDL (n : Nat) : Q := ⟨n, 100, by omega⟩

/-- `n` grams in kg (`n / 1000`). -/
def grams (n : Nat) : Q := ⟨n, 1000, by omega⟩

/-- `n` milligrams in kg (`n / 10^6`). -/
def milligrams (n : Nat) : Q := ⟨n, 1000000, by omega⟩

/-- `n` tenths of a gram in kg (`n / 10000`), e.g. `75` → `7.5 g`. -/
def deciGrams (n : Nat) : Q := ⟨n, 10000, by omega⟩

def hourSec : Nat := 3600

theorem mgPerDL_20_eq_mgPerL_200 : Q.equiv (mgPerDL 20) (mgPerL 200) := by decide

/-! ## Generic Dose Banding & Worst-Case Interval Assessment -/

/-- One dose band `{ id, upper }` matching `data/toxicology_reference.json`.
    A dose belongs to the first band with `upper = none` or `dose < upper`. -/
structure DoseBand where
  id : String
  upper : Option Q
  deriving Repr

/-- An absolute referral mass rule (e.g., 7.5 g from age 14y, 10 g from age 6y, 6.5 g all ages). -/
structure AbsoluteReferralRule where
  massKg : Q
  appliesFromAgeSec : Option Nat
  deriving Repr

/-- 0-based band index for a dose `d`, matching `bandOfDose` in `science/dose_assessment.js:39-45`. -/
def bandIndexOfDose : List DoseBand → Q → Nat
  | [], _ => 0
  | b :: rest, d =>
    match b.upper with
    | none => 0
    | some u => if d < u then 0 else 1 + bandIndexOfDose rest d

/-- Monotonicity of dose banding: a higher dose per body mass NEVER falls into a lower band. -/
theorem bandIndexOfDose_monotone (bands : List DoseBand) {d₁ d₂ : Q} (hle : d₁ ≤ d₂) :
    bandIndexOfDose bands d₁ ≤ bandIndexOfDose bands d₂ := by
  induction bands with
  | nil => exact Nat.le_refl 0
  | cons b rest ih =>
    unfold bandIndexOfDose
    cases hu : b.upper with
    | none => exact Nat.le_refl 0
    | some u =>
      dsimp only
      by_cases h1 : d₁ < u
      · rw [ite_eq_left h1]; exact Nat.zero_le _
      · have h2 : ¬ (d₂ < u) := by
          intro hd2
          exact h1 (Q.lt_of_le_of_lt hle hd2)
        rw [ite_eq_right h1, ite_eq_right h2]
        exact Nat.add_le_add_left ih 1

/-- Whether an absolute referral rule applies at `age : Option Nat`.
    Matching `science/dose_assessment.js:62`: when `age = none`, every rule applies
    (worst-case propagation). -/
def ruleApplies (rule : AbsoluteReferralRule) (age : Option Nat) : Bool :=
  match rule.appliesFromAgeSec, age with
  | none, _ => true
  | some _, none => true
  | some minAge, some a => decide (minAge ≤ a)

/-- Safety lemma: Unknown age (`none`) activates every rule that any known age activates. -/
theorem ruleApplies_unknown_age_dominates (rule : AbsoluteReferralRule) (a : Nat) :
    ruleApplies rule (some a) = true → ruleApplies rule none = true := by
  unfold ruleApplies
  cases rule.appliesFromAgeSec <;> simp

/-- Whether `activeMass` reaches at least one applicable absolute referral rule. -/
def reachesAnyReferralRule (rules : List AbsoluteReferralRule) (age : Option Nat) (activeMass : Q) : Bool :=
  rules.any (fun r => ruleApplies r age && decide (r.massKg ≤ activeMass))

/-- Monotonicity in active mass: larger active mass never clears a referral trigger. -/
theorem reachesAnyReferralRule_mono_mass (rules : List AbsoluteReferralRule) (age : Option Nat)
    {m₁ m₂ : Q} (hm : m₁ ≤ m₂)
    (h : reachesAnyReferralRule rules age m₁ = true) :
    reachesAnyReferralRule rules age m₂ = true := by
  unfold reachesAnyReferralRule at h ⊢
  rw [List.any_eq_true] at h ⊢
  rcases h with ⟨r, hrMem, hrCond⟩
  refine ⟨r, hrMem, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrCond ⊢
  exact ⟨hrCond.1, Q.le_trans hrCond.2 hm⟩

/-- **Safety Theorem (Unknown-Age Worst-Case Referral, finding `Tf3efc4b1`)**:
    If a known age `a` triggers absolute-mass referral, then omitting age (`none`)
    ALSO triggers absolute-mass referral. -/
theorem unknown_age_worst_case_referral (rules : List AbsoluteReferralRule) (a : Nat) (activeMass : Q)
    (h : reachesAnyReferralRule rules (some a) activeMass = true) :
    reachesAnyReferralRule rules none activeMass = true := by
  unfold reachesAnyReferralRule at h ⊢
  rw [List.any_eq_true] at h ⊢
  rcases h with ⟨r, hrMem, hrCond⟩
  refine ⟨r, hrMem, ?_⟩
  simp only [Bool.and_eq_true] at hrCond ⊢
  exact ⟨ruleApplies_unknown_age_dominates r a hrCond.1, hrCond.2⟩

/-- Result of interval-based ingestion assessment (`science/dose_assessment.js:56-72`). -/
structure IngestionAssessment where
  activeAmount : ClosedInterval
  dosePerBodyMass : ClosedInterval
  bestCaseBandIdx : Nat
  worstCaseBandIdx : Nat
  reachesAbsoluteReferralMass : Bool
  deriving Repr

/-- Exact rational interval assessment for uncertain amount, active fraction, and body mass. -/
def assessIngestion
    (bands : List DoseBand)
    (rules : List AbsoluteReferralRule)
    (amount activeFraction bodyMass : ClosedInterval)
    (hA : amount.nonneg) (hF : activeFraction.nonneg) (hM : bodyMass.pos)
    (age : Option Nat) : IngestionAssessment :=
  let active := ClosedInterval.scale amount activeFraction hA hF
  have hActiveNonneg : active.nonneg := by
    change (0 : Q) ≤ amount.low * activeFraction.low
    exact Q.le_trans (by decide : (0 : Q) ≤ (0 : Q) * (0 : Q))
      (Q.mul_le_mul_nonneg (Q.le_refl 0) (Q.le_refl 0) hA hF)
  let dose := ClosedInterval.divPos active bodyMass hActiveNonneg hM
  { activeAmount := active
    dosePerBodyMass := dose
    bestCaseBandIdx := bandIndexOfDose bands dose.low
    worstCaseBandIdx := bandIndexOfDose bands dose.high
    reachesAbsoluteReferralMass := reachesAnyReferralRule rules age active.high }

/-- **Master Soundness Theorem for Worst-Case Interval Dose Assessment**:
    For EVERY true ingested amount `a ∈ amount`, true active fraction `f ∈ activeFraction`,
    and true body mass `m ∈ bodyMass`:
    1. The true dose per body mass `a * f / m` lies in `res.dosePerBodyMass`.
    2. The true band index is bracketed: `res.bestCaseBandIdx ≤ trueBand ≤ res.worstCaseBandIdx`.
    3. If the true active mass `a * f` triggers an applicable absolute referral rule,
       then `res.reachesAbsoluteReferralMass = true`. -/
theorem assessIngestion_worst_case_sound
    (bands : List DoseBand)
    (rules : List AbsoluteReferralRule)
    (amount activeFraction bodyMass : ClosedInterval)
    (hA : amount.nonneg) (hF : activeFraction.nonneg) (hM : bodyMass.pos)
    (age : Option Nat)
    {a f m : Q} (ha : amount.mem a) (hf : activeFraction.mem f) (hm : bodyMass.mem m) :
    let res := assessIngestion bands rules amount activeFraction bodyMass hA hF hM age
    let hmPos : (0 : Q) < m := Q.lt_of_lt_of_le hM hm.1
    let trueDose := Q.divPos (a * f) m hmPos
    res.dosePerBodyMass.mem trueDose ∧
    res.bestCaseBandIdx ≤ bandIndexOfDose bands trueDose ∧
    bandIndexOfDose bands trueDose ≤ res.worstCaseBandIdx ∧
    (reachesAnyReferralRule rules age (a * f) = true → res.reachesAbsoluteReferralMass = true) := by
  intro res hmPos trueDose
  have hActMem : res.activeAmount.mem (a * f) := ClosedInterval.mem_scale hA hF ha hf
  have hActNonneg : res.activeAmount.nonneg := by
    change (0 : Q) ≤ amount.low * activeFraction.low
    exact Q.le_trans (by decide : (0 : Q) ≤ (0 : Q) * (0 : Q))
      (Q.mul_le_mul_nonneg (Q.le_refl 0) (Q.le_refl 0) hA hF)
  have hDoseMem : res.dosePerBodyMass.mem trueDose :=
    ClosedInterval.mem_divPos hActNonneg hM hActMem hm
  refine ⟨hDoseMem, ?_, ?_, ?_⟩
  · exact bandIndexOfDose_monotone bands hDoseMem.1
  · exact bandIndexOfDose_monotone bands hDoseMem.2
  · intro hTrig
    exact reachesAnyReferralRule_mono_mass rules age hActMem.2 hTrig

/-! ## Substance Rule Tables (Exact Constants from `data/toxicology_reference.json`) -/

/-- Paracetamol dose bands: `< 75`, `75..<140`, `≥ 140 mg/kg` (DACH-conservative). -/
def paracetamolBands : List DoseBand :=
  [ { id := "below_75_mg_per_kg", upper := some (mgPerKg 75) }
  , { id := "from_75_below_140_mg_per_kg", upper := some (mgPerKg 140) }
  , { id := "from_140_mg_per_kg", upper := none } ]

/-- Paracetamol absolute referral masses:
    - 10 g from age 6 years (Dart et al. 2006)
    - 7.5 g from age 14 years (DE Fachinformation Paracetamol Kabi 2025; CH ARS MEDICI 2008) -/
def paracetamolAbsoluteRules : List AbsoluteReferralRule :=
  [ { massKg := grams 10, appliesFromAgeSec := some (6 * julianYearSec) }
  , { massKg := deciGrams 75, appliesFromAgeSec := some (14 * julianYearSec) } ]

/-- Theorem: Paracetamol shipped high-risk threshold (`140 mg/kg`) is strictly conservative
    (≤ every non-risk-patient DACH/US/UK threshold: 140 DE children, 150 AT/DE/UK, 200 CH/DE/US),
    and the DE/CH 7.5 g adult threshold is strictly below the US 10 g threshold. -/
theorem paracetamol_dach_conservative :
    mgPerKg 75 < mgPerKg 140 ∧
    mgPerKg 140 ≤ mgPerKg 140 ∧
    mgPerKg 140 ≤ mgPerKg 150 ∧
    mgPerKg 140 ≤ mgPerKg 200 ∧
    deciGrams 75 < grams 10 := by
  decide

/-- Concrete clinical case (`Tf3efc4b1`): A 140 kg adult with unknown age ingesting 10 g
    paracetamol (`71.4 mg/kg < 75 mg/kg`) MUST still trigger `reachesAbsoluteReferralMass = true`. -/
theorem paracetamol_heavy_adult_unknown_age_10g :
    let res := assessIngestion paracetamolBands paracetamolAbsoluteRules
      (ClosedInterval.point (grams 10))
      (ClosedInterval.point 1)
      (ClosedInterval.point (Q.ofNat 140))
      (by decide) (by decide) (by decide) none
    res.worstCaseBandIdx = 0 ∧ res.reachesAbsoluteReferralMass = true := by
  decide

/-- End-to-end clinical composition with KiGGS (`BodyMass`):
    A 3-year-old child (`3y + 1s`) of unknown body weight who ingests `1.7 g` paracetamol:
    - Against the 14 kg APLS point estimate alone, `1.7 g / 14 kg ≈ 121.4 mg/kg` (band 1, `< 140`).
    - Propagated over the KiGGS `[11.72, 22.12]` kg range, the worst-case dose is
      `1.7 g / 11.72 kg ≈ 145.05 mg/kg ≥ 140 mg/kg` (band 2: immediate hospital admission)! -/
theorem paracetamol_3yo_kiggs_worst_case_escalates :
    (match estimateBodyMassFromAge (3 * julianYearSec + 1) with
     | none => false
     | some bm =>
       let pointRes := assessIngestion paracetamolBands paracetamolAbsoluteRules
         (ClosedInterval.point (deciGrams 17)) (ClosedInterval.point 1)
         (ClosedInterval.point bm.estimate)
         (by decide) (by decide) (Q.lt_of_lt_of_le bm.rangePos bm.estimateInRange.1)
         (some (3 * julianYearSec + 1))
       let rangeRes := assessIngestion paracetamolBands paracetamolAbsoluteRules
         (ClosedInterval.point (deciGrams 17)) (ClosedInterval.point 1)
         bm.range
         (by decide) (by decide) bm.rangePos
         (some (3 * julianYearSec + 1))
       pointRes.worstCaseBandIdx == 1 && rangeRes.worstCaseBandIdx == 2) = true := by
  decide

/-- Elemental iron fractions by iron salt (`Manoguerra et al. 2005`). -/
def ironFractionFumarate  : Q := ⟨33, 100, by omega⟩
def ironFractionSulfate   : Q := ⟨20, 100, by omega⟩
def ironFractionGluconate : Q := ⟨12, 100, by omega⟩

/-- Iron elemental dose bands (`< 20`, `20..<40`, `40..<60`, `≥ 60 mg/kg`). -/
def ironBands : List DoseBand :=
  [ { id := "minimal", upper := some (mgPerKg 20) }
  , { id := "gastrointestinal", upper := some (mgPerKg 40) }
  , { id := "referral", upper := some (mgPerKg 60) }
  , { id := "severe", upper := none } ]

theorem iron_fractions_and_bands_ordered :
    (0 : Q) < ironFractionGluconate ∧
    ironFractionGluconate < ironFractionSulfate ∧
    ironFractionSulfate < ironFractionFumarate ∧
    mgPerKg 20 < mgPerKg 40 ∧
    mgPerKg 40 < mgPerKg 60 := by
  decide

/-- Acetylsalicylic acid (aspirin) dose bands (`Temple 1981`, `Chyka et al. 2007`):
    `< 150`, `150..<300`, `300..<500`, `≥ 500 mg/kg`, plus `6.5 g` absolute referral mass. -/
def asaBands : List DoseBand :=
  [ { id := "minimal", upper := some (mgPerKg 150) }
  , { id := "mild_to_moderate", upper := some (mgPerKg 300) }
  , { id := "serious", upper := some (mgPerKg 500) }
  , { id := "potentially_lethal", upper := none } ]

def asaAbsoluteRules : List AbsoluteReferralRule :=
  [ { massKg := deciGrams 65, appliesFromAgeSec := none } ]

/-- Formal record of the DACH pediatric caution gap: the German Aspirin 500 mg
    Fachinformation (Bayer Vital, 03/2026) warns that `100 mg/kg` can already be a
    fatal single dose in children, strictly below the `150 mg/kg` Temple/AACT band. -/
theorem asa_german_pediatric_warning_below_minimal_band :
    mgPerKg 100 < mgPerKg 150 ∧
    mgPerKg 150 < mgPerKg 300 ∧
    mgPerKg 300 < mgPerKg 500 := by
  decide

/-! ## Rumack–Matthew Paracetamol Nomogram -/

inductive NomogramLine where
  | treatment100  -- 100 mg/L at 4 h (UK MHRA 2012; DE risk patients per Munich article)
  | treatment150  -- 150 mg/L at 4 h (DACH standard: Tox Info Suisse, Munich; US AACT)
  | original200   -- 200 mg/L at 4 h (Rumack & Matthew 1975; Fluimucil DE label)
  deriving DecidableEq, Repr, BEq

def NomogramLine.refConcAt4h : NomogramLine → Q
  | .treatment100 => mgPerL 100
  | .treatment150 => mgPerL 150
  | .original200  => mgPerL 200

/-- Last defining time point in seconds (15 h = 54000 s for UK `treatment100`,
    24 h = 86400 s for `treatment150` and `original200`). -/
def NomogramLine.lastDefiningSec : NomogramLine → Nat
  | .treatment100 => 15 * hourSec
  | .treatment150 => 24 * hourSec
  | .original200  => 24 * hourSec

def nomogramValidFromSec : Nat := 4 * hourSec   -- 14400 s
def nomogramValidUntilSec : Nat := 24 * hourSec -- 86400 s
def nomogramHalfLifeSec : Nat := 4 * hourSec    -- 14400 s

inductive NomogramWindowStatus where
  | beforeValidityWindow
  | valid (extrapolated : Bool)
  | afterValidityWindow
  deriving DecidableEq, Repr, BEq

/-- Exact validity window and extrapolation check, matching `paracetamolNomogram`
    (`science/dose_assessment.js:81-103`). -/
def nomogramWindowStatus (line : NomogramLine) (timeSec : Nat) : NomogramWindowStatus :=
  if timeSec < nomogramValidFromSec then
    .beforeValidityWindow
  else if timeSec > nomogramValidUntilSec then
    .afterValidityWindow
  else
    .valid (decide (timeSec > line.lastDefiningSec))

/-- Exact rational nomogram threshold at integer 4-hour steps `t = 4 + 4*step` hours
    (`step = 0 → 4h, 1 → 8h, 2 → 12h, 3 → 16h, 4 → 20h, 5 → 24h`):
    `threshold = refConcAt4h / 2^step`. -/
def nomogramThresholdAt4hStep (line : NomogramLine) (step : Nat) : Q :=
  Q.divPos line.refConcAt4h ((Q.ofNat 2).pow step) (Q.pow_pos (by decide : (0 : Q) < 2) step)

/-- Theorem: UK `treatment_100` line is VALID at 16 h (not refused at 15 h!),
    flagged as `extrapolated = true`, and `20 mg/L` is strictly above its `12.5 mg/L` threshold
    (directly verifying lenses finding `Tefe17995`). -/
theorem uk_nomogram_16h_valid_extrapolated_and_treated :
    nomogramWindowStatus .treatment100 (15 * hourSec) = .valid false ∧
    nomogramWindowStatus .treatment100 (16 * hourSec) = .valid true ∧
    nomogramWindowStatus .treatment150 (16 * hourSec) = .valid false ∧
    nomogramWindowStatus .treatment150 (2 * hourSec) = .beforeValidityWindow ∧
    nomogramWindowStatus .treatment150 (30 * hourSec) = .afterValidityWindow ∧
    Q.equiv (nomogramThresholdAt4hStep .treatment100 3) ⟨125, 10000, by omega⟩ ∧
    nomogramThresholdAt4hStep .treatment100 3 ≤ mgPerL 20 := by
  decide

/-- Classic verified Rumack–Matthew exact rational checkpoints (`tests/science.test.js:187-207`):
    - `original_200` at 16 h (step 3) = `25 mg/L`
    - `treatment_150` at 8 h (step 1) = `75 mg/L`
    - `treatment_100` at 8 h (step 1) = `50 mg/L` (`70 mg/L` treated on UK line, below US/DACH line) -/
theorem nomogram_exact_checkpoints :
    Q.equiv (nomogramThresholdAt4hStep .original200 3) (mgPerL 25) ∧
    Q.equiv (nomogramThresholdAt4hStep .treatment150 1) (mgPerL 75) ∧
    Q.equiv (nomogramThresholdAt4hStep .treatment100 1) (mgPerL 50) ∧
    nomogramThresholdAt4hStep .treatment100 1 ≤ mgPerL 70 ∧
    mgPerL 70 < nomogramThresholdAt4hStep .treatment150 1 := by
  decide

/-- **Line Dominance Theorem**: At EVERY 4-hour step `step`,
    `treatment_100 ≤ treatment_150 ≤ original_200`, so a stricter nomogram line
    treats every patient who would be treated on a higher line. -/
theorem nomogram_line_dominance (step : Nat) :
    nomogramThresholdAt4hStep .treatment100 step ≤ nomogramThresholdAt4hStep .treatment150 step ∧
    nomogramThresholdAt4hStep .treatment150 step ≤ nomogramThresholdAt4hStep .original200 step := by
  have hpowPos : (0 : Q) < (Q.ofNat 2).pow step := Q.pow_pos (by decide : (0 : Q) < 2) step
  constructor
  · exact Q.divPos_le_divPos (by decide) hpowPos hpowPos (by decide) (Q.le_refl _)
  · exact Q.divPos_le_divPos (by decide) hpowPos hpowPos (by decide) (Q.le_refl _)

/-! ## Laboratory Formulas & Toxic Alcohol Thresholds -/

/-- Calculated osmolality (`2 [Na+] + [glucose] + [urea] + [ethanol]`) and osmolal gap. -/
def calculatedOsmolality (sodium glucose urea ethanol : Q) : Q :=
  Q.ofNat 2 * sodium + glucose + urea + ethanol

def osmolalGap (measuredOsmolality sodium glucose urea ethanol : Q) : Q :=
  measuredOsmolality - calculatedOsmolality sodium glucose urea ethanol

/-- Upper-bound concentration estimate from osmolal gap (`max(0, gap - baselineGap) * molarMass`). -/
def concentrationFromOsmolalGap (gap baselineGap molarMass : Q) : Q :=
  Q.maxQ 0 (gap - baselineGap) * molarMass

/-- Anion gap `[Na+] - [Cl-] - [HCO3-]` in `mol/m³` (`mmol/L`). -/
def anionGap (sodium chloride bicarbonate : Q) : Q :=
  sodium - chloride - bicarbonate

/-- Toxic alcohol (methanol & ethylene glycol) reference thresholds (`data/toxicology_reference.json`):
    - Antidote treatment concentration: `20 mg/dL = 200 mg/L` (`0.2 kg/m³`)
    - DACH haemodialysis criterion (Tox Info Suisse / Fomepizole DE label): `500 mg/L` (`0.5 kg/m³`) -/
def toxicAlcoholTreatmentConc : Q := mgPerDL 20
def toxicAlcoholDialysisConc  : Q := mgPerL 500

theorem toxic_alcohol_thresholds_ordered :
    Q.equiv toxicAlcoholTreatmentConc (mgPerL 200) ∧
    toxicAlcoholTreatmentConc < toxicAlcoholDialysisConc := by
  decide

theorem concentrationFromOsmolalGap_nonneg (gap baselineGap molarMass : Q)
    (hm : (0 : Q) ≤ molarMass) :
    (0 : Q) ≤ concentrationFromOsmolalGap gap baselineGap molarMass := by
  unfold concentrationFromOsmolalGap
  have h1 : (0 : Q) ≤ Q.maxQ 0 (gap - baselineGap) := Q.left_le_maxQ 0 _
  exact Q.le_trans (by decide : (0 : Q) ≤ (0 : Q) * (0 : Q))
    (Q.mul_le_mul_nonneg (Q.le_refl 0) (Q.le_refl 0) h1 hm)

/-! ## Poisoning Severity Score (Persson et al. 1998) -/

/-- All 12 organ systems of the Poisoning Severity Score (`data/toxicology_reference.json:793-806`). -/
inductive PssOrganSystem where
  | gastrointestinal
  | respiratory
  | nervous
  | cardiovascular
  | metabolic
  | liver
  | kidney
  | blood
  | muscular
  | localSkin
  | localEye
  | localBiteOrSting
  deriving DecidableEq, Repr, BEq

def PssOrganSystem.all : List PssOrganSystem :=
  [ .gastrointestinal, .respiratory, .nervous, .cardiovascular, .metabolic, .liver,
    .kidney, .blood, .muscular, .localSkin, .localEye, .localBiteOrSting ]

theorem PssOrganSystem.all_count : PssOrganSystem.all.length = 12 := by decide

theorem PssOrganSystem.mem_all (s : PssOrganSystem) : s ∈ PssOrganSystem.all := by
  cases s <;> simp [all]

/-- PSS grade `0..4` (`0 = none`, `1 = minor`, `2 = moderate`, `3 = severe`, `4 = fatal`). -/
abbrev PssGrade := Fin 5

def foldMaxGrade (init : PssGrade) : List PssGrade → PssGrade
  | [] => init
  | g :: gs => foldMaxGrade (if init.val ≥ g.val then init else g) gs

theorem foldMaxGrade_ge_init (init : PssGrade) (gs : List PssGrade) :
    init.val ≤ (foldMaxGrade init gs).val := by
  induction gs generalizing init with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    unfold foldMaxGrade
    split
    · exact ih init
    · next hnot =>
      have hle : init.val ≤ g.val := by omega
      exact Nat.le_trans hle (ih g)

theorem foldMaxGrade_ge_mem (init : PssGrade) (gs : List PssGrade) {g : PssGrade} (h : g ∈ gs) :
    g.val ≤ (foldMaxGrade init gs).val := by
  induction gs generalizing init with
  | nil => cases h
  | cons x xs ih =>
    unfold foldMaxGrade
    cases h with
    | head =>
      split
      · next hge => exact Nat.le_trans hge (foldMaxGrade_ge_init init xs)
      · exact foldMaxGrade_ge_init g xs
    | tail _ hmem =>
      exact ih _ hmem

theorem foldMaxGrade_le_of_all_le (init : PssGrade) (gs : List PssGrade) (k : Nat)
    (hi : init.val ≤ k) (hg : ∀ g ∈ gs, g.val ≤ k) :
    (foldMaxGrade init gs).val ≤ k := by
  induction gs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    unfold foldMaxGrade
    have hx : x.val ≤ k := hg x List.mem_cons_self
    have hxs : ∀ g ∈ xs, g.val ≤ k := fun g hm => hg g (List.mem_cons_of_mem x hm)
    split
    · exact ih init hi hxs
    · exact ih x hx hxs

/-- Overall Poisoning Severity Score = maximum grade across all 12 organ systems. -/
def overallPss (grades : PssOrganSystem → PssGrade) : PssGrade :=
  foldMaxGrade ⟨0, by omega⟩ (PssOrganSystem.all.map grades)

/-- PSS invariant 1: The overall grade is at least as high as every organ system's grade. -/
theorem overallPss_ge_organ (grades : PssOrganSystem → PssGrade) (s : PssOrganSystem) :
    (grades s).val ≤ (overallPss grades).val := by
  unfold overallPss
  apply foldMaxGrade_ge_mem
  exact List.mem_map_of_mem (PssOrganSystem.mem_all s)

/-- PSS invariant 2: Overall PSS is monotone — worsening any organ system never lowers the score. -/
theorem overallPss_monotone (g₁ g₂ : PssOrganSystem → PssGrade)
    (h : ∀ s, (g₁ s).val ≤ (g₂ s).val) :
    (overallPss g₁).val ≤ (overallPss g₂).val := by
  unfold overallPss
  apply foldMaxGrade_le_of_all_le
  · exact Nat.zero_le _
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨s, _, rfl⟩
    exact Nat.le_trans (h s) (overallPss_ge_organ g₂ s)

/-- PSS invariant 3: Overall PSS is fatal (`4`) if and only if at least one organ system is grade `4`. -/
theorem overallPss_fatal_iff (grades : PssOrganSystem → PssGrade) :
    (overallPss grades).val = 4 ↔ ∃ s : PssOrganSystem, (grades s).val = 4 := by
  constructor
  · intro h4
    by_cases hex : ∃ s : PssOrganSystem, (grades s).val = 4
    · exact hex
    · exfalso
      have hle3 : (overallPss grades).val ≤ 3 := by
        unfold overallPss
        apply foldMaxGrade_le_of_all_le
        · exact Nat.zero_le 3
        · intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨s, _, rfl⟩
          have hlt5 : (grades s).val < 5 := (grades s).isLt
          have hne4 : (grades s).val ≠ 4 := fun eq4 => hex ⟨s, eq4⟩
          omega
      omega
  · rintro ⟨s, hs⟩
    have hge : 4 ≤ (overallPss grades).val := by
      rw [← hs]; exact overallPss_ge_organ grades s
    have hlt : (overallPss grades).val < 5 := (overallPss grades).isLt
    omega

end ToxRules.DoseAssessment
