import ToxRules.Basic

/-!
# Pediatric Body-Mass Estimation & German RKI KiGGS Centile Table

Formalizes `estimateBodyMassFromAge` (`science/dose_assessment.js:21-34`) and the
complete 17-row German KiGGS weight-for-age reference table (`data/toxicology_reference.json:439-736`)
using exact rationals `Q`:

- **APLS point estimates** (`0–12 m`, `1–5 y`, `6–12 y`):
  `estimate = slope * floor(age / age_unit) + intercept`
- **KiGGS 3rd–97th centile bracket hull** (RKI 2013, KiGGS 2003–2006 + Voigt et al. 2006 at birth):
  for `rows[i].age ≤ age < rows[i+1].age`,
  `low = min(rows[i].female.p3, rows[i].male.p3, estimate)`
  `high = max(rows[i+1].female.p97, rows[i+1].male.p97, estimate)`

Proven invariants:
1. All 17 KiGGS rows have strictly increasing ages, strictly ordered positive centiles
   (`0 < p3 < p50 < p97`), and strictly monotone centiles across every consecutive age bracket.
2. For every child age in `[0, 13 Julian years)`, `estimateBodyMassFromAge` returns a valid
   closed interval `[low, high]` with **strictly positive** lower bound (`0 < low`),
   guaranteeing that worst-case dose division (`activeAmount / bodyMass`) can NEVER divide by zero.
3. The returned interval always contains both the APLS point estimate AND the full
   both-sex KiGGS `[p3(lower), p97(upper)]` hull.
-/

namespace ToxRules.BodyMass

/-- Exact time constants in seconds, matching `science/units.js`. -/
def julianYearSec : Nat := 31557600
def monthSec : Nat := 2629800  -- julianYearSec / 12

theorem month_times_12 : monthSec * 12 = julianYearSec := by decide

/-- Helper constructor for exact hundredths of a kilogram (`n / 100` kg). -/
def kgCenti (n : Nat) : Q := ⟨n, 100, by omega⟩

/-- Sex-specific weight centiles (kg) at one age point. -/
structure SexCentiles where
  p3 : Q
  p50 : Q
  p97 : Q
  deriving Repr

/-- One row of the RKI KiGGS weight-for-age centile table. -/
structure CentileRow where
  ageSec : Nat
  label : String
  female : SexCentiles
  male : SexCentiles
  deriving Repr

/-- All 17 rows of `body_mass_estimation.weight_for_age_centiles.rows`
    from `data/toxicology_reference.json` (exact hundredths of a kilogram). -/
def kiggsTable : Array CentileRow :=
  #[ { ageSec := 0,         label := "0 months", female := ⟨kgCenti 259,  kgCenti 339,  kgCenti 418⟩,  male := ⟨kgCenti 270,  kgCenti 353,  kgCenti 435⟩ }
   , { ageSec := 7889400,   label := "3 months", female := ⟨kgCenti 444,  kgCenti 561,  kgCenti 705⟩,  male := ⟨kgCenti 479,  kgCenti 613,  kgCenti 762⟩ }
   , { ageSec := 15778800,  label := "6 months", female := ⟨kgCenti 591,  kgCenti 730,  kgCenti 905⟩,  male := ⟨kgCenti 634,  kgCenti 796,  kgCenti 985⟩ }
   , { ageSec := 23668200,  label := "9 months", female := ⟨kgCenti 689,  kgCenti 843,  kgCenti 1040⟩, male := ⟨kgCenti 738,  kgCenti 915,  kgCenti 1130⟩ }
   , { ageSec := 31557600,  label := "1 years",  female := ⟨kgCenti 767,  kgCenti 934,  kgCenti 1153⟩, male := ⟨kgCenti 814,  kgCenti 1003, kgCenti 1240⟩ }
   , { ageSec := 63115200,  label := "2 years",  female := ⟨kgCenti 982,  kgCenti 1195, kgCenti 1494⟩, male := ⟨kgCenti 1037, kgCenti 1268, kgCenti 1580⟩ }
   , { ageSec := 94672800,  label := "3 years",  female := ⟨kgCenti 1172, kgCenti 1442, kgCenti 1840⟩, male := ⟨kgCenti 1229, kgCenti 1503, kgCenti 1902⟩ }
   , { ageSec := 126230400, label := "4 years",  female := ⟨kgCenti 1335, kgCenti 1660, kgCenti 2169⟩, male := ⟨kgCenti 1396, kgCenti 1715, kgCenti 2212⟩ }
   , { ageSec := 157788000, label := "5 years",  female := ⟨kgCenti 1499, kgCenti 1884, kgCenti 2524⟩, male := ⟨kgCenti 1539, kgCenti 1905, kgCenti 2519⟩ }
   , { ageSec := 189345600, label := "6 years",  female := ⟨kgCenti 1678, kgCenti 2135, kgCenti 2937⟩, male := ⟨kgCenti 1715, kgCenti 2150, kgCenti 2956⟩ }
   , { ageSec := 220903200, label := "7 years",  female := ⟨kgCenti 1861, kgCenti 2406, kgCenti 3420⟩, male := ⟨kgCenti 1928, kgCenti 2458, kgCenti 3557⟩ }
   , { ageSec := 252460800, label := "8 years",  female := ⟨kgCenti 2040, kgCenti 2701, kgCenti 3997⟩, male := ⟨kgCenti 2131, kgCenti 2766, kgCenti 4193⟩ }
   , { ageSec := 284018400, label := "9 years",  female := ⟨kgCenti 2238, kgCenti 3055, kgCenti 4730⟩, male := ⟨kgCenti 2345, kgCenti 3100, kgCenti 4858⟩ }
   , { ageSec := 315576000, label := "10 years", female := ⟨kgCenti 2456, kgCenti 3468, kgCenti 5589⟩, male := ⟨kgCenti 2580, kgCenti 3479, kgCenti 5580⟩ }
   , { ageSec := 347133600, label := "11 years", female := ⟨kgCenti 2718, kgCenti 3937, kgCenti 6492⟩, male := ⟨kgCenti 2810, kgCenti 3888, kgCenti 6343⟩ }
   , { ageSec := 378691200, label := "12 years", female := ⟨kgCenti 3106, kgCenti 4487, kgCenti 7321⟩, male := ⟨kgCenti 3040, kgCenti 4325, kgCenti 7083⟩ }
   , { ageSec := 410248800, label := "13 years", female := ⟨kgCenti 3573, kgCenti 5002, kgCenti 7907⟩, male := ⟨kgCenti 3362, kgCenti 4881, kgCenti 7935⟩ } ]

theorem kiggs_size : kiggsTable.size = 17 := rfl

/-- Total bounds-checked lookup into the 17-row KiGGS table. -/
def kiggsRow (i : Fin 17) : CentileRow :=
  kiggsTable[i.val]'(by simp [kiggs_size])

def kiggsLower (i : Fin 16) : CentileRow :=
  kiggsRow ⟨i.val, by omega⟩

def kiggsUpper (i : Fin 16) : CentileRow :=
  kiggsRow ⟨i.val + 1, by omega⟩

theorem kiggs_start_zero : (kiggsRow ⟨0, by omega⟩).ageSec = 0 := rfl

theorem kiggs_end_13y : (kiggsRow ⟨16, by omega⟩).ageSec = 13 * julianYearSec := by decide

/-- Theorem: Every single KiGGS row has strictly positive, strictly ordered centiles
    `0 < p3 < p50 < p97` for both female and male children. -/
theorem kiggs_all_rows_ordered :
    ∀ i : Fin 17,
      (0 : Q) < (kiggsRow i).female.p3 ∧
      (kiggsRow i).female.p3 < (kiggsRow i).female.p50 ∧
      (kiggsRow i).female.p50 < (kiggsRow i).female.p97 ∧
      (0 : Q) < (kiggsRow i).male.p3 ∧
      (kiggsRow i).male.p3 < (kiggsRow i).male.p50 ∧
      (kiggsRow i).male.p50 < (kiggsRow i).male.p97 := by
  decide

/-- Theorem: Across all 16 consecutive age brackets, ages and all centiles (`p3`, `p50`, `p97`)
    strictly increase for both sexes. -/
theorem kiggs_strictly_monotone :
    ∀ i : Fin 16,
      (kiggsLower i).ageSec < (kiggsUpper i).ageSec ∧
      (kiggsLower i).female.p3  < (kiggsUpper i).female.p3 ∧
      (kiggsLower i).female.p50 < (kiggsUpper i).female.p50 ∧
      (kiggsLower i).female.p97 < (kiggsUpper i).female.p97 ∧
      (kiggsLower i).male.p3    < (kiggsUpper i).male.p3 ∧
      (kiggsLower i).male.p50   < (kiggsUpper i).male.p50 ∧
      (kiggsLower i).male.p97   < (kiggsUpper i).male.p97 := by
  decide

/-! ## APLS Age-to-Body-Mass Formulas -/

inductive FormulaId where
  | infant      -- 0 to < 1 year:  0.5 * floor(age / month) + 4
  | youngChild  -- 1 to < 6 years: 2 * floor(age / year) + 8
  | olderChild  -- 6 to < 13 years: 3 * floor(age / year) + 7
  deriving DecidableEq, Repr, BEq

/-- Point-estimate formula matching `body_mass_estimation.formulas` in `data/toxicology_reference.json`. -/
def aplsFormula (ageSec : Nat) : Option (FormulaId × Q) :=
  if ageSec < julianYearSec then
    let months : Nat := ageSec / monthSec
    some (.infant, ⟨1, 2, by omega⟩ * Q.ofNat months + Q.ofNat 4)
  else if ageSec < 6 * julianYearSec then
    let years : Nat := ageSec / julianYearSec
    some (.youngChild, Q.ofNat 2 * Q.ofNat years + Q.ofNat 8)
  else if ageSec < 13 * julianYearSec then
    let years : Nat := ageSec / julianYearSec
    some (.olderChild, Q.ofNat 3 * Q.ofNat years + Q.ofNat 7)
  else
    none

/-- Every APLS point estimate is strictly positive (`> 0` kg). -/
theorem aplsFormula_pos {ageSec : Nat} {fid : FormulaId} {est : Q}
    (h : aplsFormula ageSec = some (fid, est)) : (0 : Q) < est := by
  unfold aplsFormula at h
  split at h
  · injection h with hpair; cases hpair
    rw [Q.pos_iff]
    change 0 < (1 : Int) * ((ageSec / monthSec : Nat) : Int) * 1 + 4 * ((2 * 1 : Nat) : Int)
    have : (0 : Int) ≤ ((ageSec / monthSec : Nat) : Int) := Int.natCast_nonneg _
    omega
  · split at h
    · injection h with hpair; cases hpair
      rw [Q.pos_iff]
      change 0 < (2 : Int) * ((ageSec / julianYearSec : Nat) : Int) * 1 + 8 * ((1 * 1 : Nat) : Int)
      have : (0 : Int) ≤ ((ageSec / julianYearSec : Nat) : Int) := Int.natCast_nonneg _
      omega
    · split at h
      · injection h with hpair; cases hpair
        rw [Q.pos_iff]
        change 0 < (3 : Int) * ((ageSec / julianYearSec : Nat) : Int) * 1 + 7 * ((1 * 1 : Nat) : Int)
        have : (0 : Int) ≤ ((ageSec / julianYearSec : Nat) : Int) := Int.natCast_nonneg _
        omega
      · cases h

/-! ## KiGGS Bracket Lookup & Full Certified Body-Mass Estimator -/

/-- Structurally recursive bracket finder (kernel-reducible for `decide`):
    scans downward from `k` to find the largest index `i ≤ k` with `(kiggsLower i).ageSec ≤ ageSec`. -/
def findBracketDown (ageSec : Nat) : (k : Nat) → (hk : k < 16) → Fin 16
  | 0, _ => ⟨0, by omega⟩
  | k + 1, hk =>
    if (kiggsLower ⟨k + 1, hk⟩).ageSec ≤ ageSec then
      ⟨k + 1, hk⟩
    else
      findBracketDown ageSec k (by omega)

def findBracketIdx (ageSec : Nat) : Fin 16 :=
  findBracketDown ageSec 15 (by omega)

theorem findBracketDown_spec (ageSec : Nat) :
    ∀ (k : Nat) (hk : k < 16),
      ageSec < (kiggsUpper ⟨k, hk⟩).ageSec →
      let i := findBracketDown ageSec k hk
      (kiggsLower i).ageSec ≤ ageSec ∧ ageSec < (kiggsUpper i).ageSec
  | 0, _, hlt => by
    refine ⟨?_, hlt⟩
    change 0 ≤ ageSec; omega
  | k + 1, hk, hlt => by
    unfold findBracketDown
    split
    · next hge => exact ⟨hge, hlt⟩
    · next hnot =>
      have hlt' : ageSec < (kiggsUpper ⟨k, by omega⟩).ageSec := by
        have heq : (kiggsUpper ⟨k, by omega⟩) = (kiggsLower ⟨k + 1, hk⟩) := rfl
        rw [heq]; omega
      exact findBracketDown_spec ageSec k (by omega) hlt'

theorem findBracketIdx_spec (ageSec : Nat) (hlt : ageSec < 13 * julianYearSec) :
    let i := findBracketIdx ageSec
    (kiggsLower i).ageSec ≤ ageSec ∧ ageSec < (kiggsUpper i).ageSec :=
  findBracketDown_spec ageSec 15 (by omega) (by
    have h16 : (kiggsUpper ⟨15, by omega⟩).ageSec = 13 * julianYearSec := kiggs_end_13y
    omega)

/-- Result of pediatric body-mass estimation, carrying machine-checked positivity
    and containment certificates. -/
structure BodyMassEstimate where
  formula : FormulaId
  estimate : Q
  bracket : Fin 16
  range : ClosedInterval
  rangePos : range.pos
  estimateInRange : range.mem estimate
  femaleLowCovered : range.low ≤ (kiggsLower bracket).female.p3
  maleLowCovered : range.low ≤ (kiggsLower bracket).male.p3
  femaleHighCovered : (kiggsUpper bracket).female.p97 ≤ range.high
  maleHighCovered : (kiggsUpper bracket).male.p97 ≤ range.high

/-- Helper constructing a certified `BodyMassEstimate` from an APLS result. -/
def mkBodyMassEstimate (ageSec : Nat) (fid : FormulaId) (est : Q)
    (hestPos : (0 : Q) < est) : BodyMassEstimate :=
  let idx := findBracketIdx ageSec
  let loRow := kiggsLower idx
  let hiRow := kiggsUpper idx
  let low := Q.minQ (Q.minQ loRow.female.p3 loRow.male.p3) est
  let high := Q.maxQ (Q.maxQ hiRow.female.p97 hiRow.male.p97) est
  have hloOrd := kiggs_all_rows_ordered ⟨idx.val, by omega⟩
  have hlowPos : (0 : Q) < low :=
    Q.lt_minQ (Q.lt_minQ hloOrd.1 hloOrd.2.2.2.1) hestPos
  have hlowLeEst : low ≤ est := Q.minQ_le_right _ est
  have hestLeHigh : est ≤ high := Q.right_le_maxQ _ est
  have hvalid : low ≤ high := Q.le_trans hlowLeEst hestLeHigh
  { formula := fid
    estimate := est
    bracket := idx
    range := ⟨low, high, hvalid⟩
    rangePos := hlowPos
    estimateInRange := ⟨hlowLeEst, hestLeHigh⟩
    femaleLowCovered := Q.le_trans (Q.minQ_le_left _ est) (Q.minQ_le_left _ _)
    maleLowCovered := Q.le_trans (Q.minQ_le_left _ est) (Q.minQ_le_right _ _)
    femaleHighCovered := Q.le_trans (Q.left_le_maxQ _ _) (Q.left_le_maxQ _ est)
    maleHighCovered := Q.le_trans (Q.right_le_maxQ _ _) (Q.left_le_maxQ _ est) }

/-- Exact rational formalization of `estimateBodyMassFromAge` (`science/dose_assessment.js:21-34`). -/
def estimateBodyMassFromAge (ageSec : Nat) : Option BodyMassEstimate :=
  match hf : aplsFormula ageSec with
  | none => none
  | some (fid, est) => some (mkBodyMassEstimate ageSec fid est (aplsFormula_pos hf))

/-- Coverage theorem: `estimateBodyMassFromAge` succeeds for EVERY age `< 13` Julian years
    and returns `none` for every age `≥ 13` Julian years. -/
theorem estimateBodyMassFromAge_isSome_iff (ageSec : Nat) :
    (estimateBodyMassFromAge ageSec).isSome = true ↔ ageSec < 13 * julianYearSec := by
  unfold estimateBodyMassFromAge
  split
  · next hf =>
    unfold aplsFormula at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
      · split at hf
        · cases hf
        · next hge => simp [hge]
  · next fid est hf =>
    unfold aplsFormula at hf
    split at hf
    · next h1 => simp; omega
    · split at hf
      · next h2 => simp; omega
      · split at hf
        · next h3 => simp [h3]
        · cases hf

/-- Bracket validity theorem: whenever `estimateBodyMassFromAge` returns `some r`,
    the child's age truly lies inside the KiGGS bracket `[kiggsLower r.bracket, kiggsUpper r.bracket)`. -/
theorem estimateBodyMassFromAge_bracket_valid {ageSec : Nat} {r : BodyMassEstimate}
    (h : estimateBodyMassFromAge ageSec = some r) :
    (kiggsLower r.bracket).ageSec ≤ ageSec ∧ ageSec < (kiggsUpper r.bracket).ageSec := by
  have hsome : (estimateBodyMassFromAge ageSec).isSome = true := by rw [h]; rfl
  have hlt : ageSec < 13 * julianYearSec := (estimateBodyMassFromAge_isSome_iff ageSec).mp hsome
  unfold estimateBodyMassFromAge at h
  split at h
  · cases h
  · injection h with heq
    rw [← heq]
    exact findBracketIdx_spec ageSec hlt

/-- Computable verifier for exact checkpoints. -/
def checkEstimateRange (ageSec : Nat) (est lo hi : Q) : Bool :=
  match estimateBodyMassFromAge ageSec with
  | some r => decide (Q.equiv r.estimate est ∧ Q.equiv r.range.low lo ∧ Q.equiv r.range.high hi)
  | none => false

def checkEstimatePoint (ageSec : Nat) (est : Q) : Bool :=
  match estimateBodyMassFromAge ageSec with
  | some r => decide (Q.equiv r.estimate est)
  | none => false

/-- Verified checkpoints reproducing `tests/science.test.js:215-225` with exact rationals:
    - 0 s (birth): estimate 4 kg, range [2.59, 7.62] kg
    - 4 months: estimate 6 kg, range [4.44, 9.85] kg
    - 6 months + 1 s: estimate 7 kg
    - 3 years + 1 s: estimate 14 kg, range [11.72, 22.12] kg
    - 8 years + 1 s: estimate 31 kg
    - 30 years: `none` -/
theorem body_mass_checkpoints :
    checkEstimateRange 0 4 (kgCenti 259) (kgCenti 762) = true ∧
    checkEstimateRange (4 * monthSec) 6 (kgCenti 444) (kgCenti 985) = true ∧
    checkEstimatePoint (6 * monthSec + 1) 7 = true ∧
    checkEstimateRange (3 * julianYearSec + 1) 14 (kgCenti 1172) (kgCenti 2212) = true ∧
    checkEstimatePoint (8 * julianYearSec + 1) 31 = true ∧
    (estimateBodyMassFromAge (30 * julianYearSec)).isNone = true := by
  decide

end ToxRules.BodyMass
