/-!
# Core Types, Exact Rational Arithmetic, Intervals, and Jurisdiction Hierarchy

Foundation for formalizing European clinical emergency toxicology rules, starting from
the German-speaking world (DACH + Liechtenstein: Germany, Austria, Switzerland,
Liechtenstein) and extensible to the rest of Europe.

All quantitative calculations use exact rational numbers `Q` (represented transparently
as numerator/positive-denominator pairs) rather than IEEE 754 floats, eliminating
floating-point rounding drift at clinical decision boundaries.
-/

namespace ToxRules

/-! ## Exact rational numbers -/

/-- Exact rational number `num / den` with `den > 0`.
    Using an unreduced transparent representation keeps order and arithmetic
    comparisons directly decidable and amenable to `omega` / `grind`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den := by omega
  deriving Repr

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨n, 1, by omega⟩

instance : OfNat Q n where ofNat := Q.ofNat n

/-- Rational order by cross-multiplication (`num₁ · den₂ ≤ num₂ · den₁`). -/
instance : LE Q where
  le a b := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Strict rational order by cross-multiplication. -/
instance : LT Q where
  lt a b := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

/-- Semantic rational equality (`a.num * b.den = b.num * a.den`). -/
def equiv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

instance (a b : Q) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact division by a strictly positive rational (`0 < b`). -/
def divPos (a b : Q) (hb : (0 : Q) < b) : Q :=
  ⟨a.num * b.den, a.den * b.num.toNat, by
    have hb_num : 0 < b.num := by
      have : (0 : Int) * b.den < b.num * 1 := hb
      omega
    exact Nat.mul_pos a.den_pos (by omega)⟩

def minQ (a b : Q) : Q := if a ≤ b then a else b
def maxQ (a b : Q) : Q := if a ≤ b then b else a

instance : Add Q where add := Q.add
instance : Sub Q where sub := Q.sub
instance : Mul Q where mul := Q.mul

/-- Exact integer power `a ^ n`. -/
def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => a * a.pow n

theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem nonneg_iff (a : Q) : (0 : Q) ≤ a ↔ 0 ≤ a.num := by
  change (0 : Int) * a.den ≤ a.num * 1 ↔ 0 ≤ a.num
  omega

theorem pos_iff (a : Q) : (0 : Q) < a ↔ 0 < a.num := by
  change (0 : Int) * a.den < a.num * 1 ↔ 0 < a.num
  omega

theorem le_refl (a : Q) : a ≤ a := by
  change a.num * a.den ≤ a.num * a.den
  omega

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have h1' : a.num * b.den ≤ b.num * a.den := h1
  have h2' : b.num * c.den ≤ c.num * b.den := h2
  have ha : (0 : Int) < a.den := den_int_pos a
  have hb : (0 : Int) < b.den := den_int_pos b
  have hc : (0 : Int) < c.den := den_int_pos c
  have m1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right h1' (by omega)
  have m2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right h2' (by omega)
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have h1' : a.num * b.den ≤ b.num * a.den := h1
  have h2' : b.num * c.den < c.num * b.den := h2
  have ha : (0 : Int) < a.den := den_int_pos a
  have hb : (0 : Int) < b.den := den_int_pos b
  have hc : (0 : Int) < c.den := den_int_pos c
  have m1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right h1' (by omega)
  have m2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right h2' ha
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (by omega)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have h1' : a.num * b.den < b.num * a.den := h1
  have h2' : b.num * c.den ≤ c.num * b.den := h2
  have ha : (0 : Int) < a.den := den_int_pos a
  have hb : (0 : Int) < b.den := den_int_pos b
  have hc : (0 : Int) < c.den := den_int_pos c
  have m1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right h1' hc
  have m2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right h2' (by omega)
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (by omega)

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := by
  have : a.num * b.den < b.num * a.den := h
  change a.num * b.den ≤ b.num * a.den
  omega

theorem not_le_of_lt {a b : Q} (h : a < b) : ¬ (b ≤ a) := by
  intro hba
  have : a.num * b.den < b.num * a.den := h
  have : b.num * a.den ≤ a.num * b.den := hba
  omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  change a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den
  omega

theorem minQ_le_left (a b : Q) : minQ a b ≤ a := by
  unfold minQ; split
  · exact le_refl a
  · next h =>
    rcases le_total a b with hab | hba
    · exact False.elim (h hab)
    · exact hba

theorem minQ_le_right (a b : Q) : minQ a b ≤ b := by
  unfold minQ; split
  · assumption
  · exact le_refl b

theorem left_le_maxQ (a b : Q) : a ≤ maxQ a b := by
  unfold maxQ; split
  · assumption
  · exact le_refl a

theorem right_le_maxQ (a b : Q) : b ≤ maxQ a b := by
  unfold maxQ; split
  · exact le_refl b
  · next h =>
    rcases le_total a b with hab | hba
    · exact False.elim (h hab)
    · exact hba

theorem mul_le_mul_nonneg {a₁ a₂ b₁ b₂ : Q}
    (ha₁ : (0 : Q) ≤ a₁) (hb₁ : (0 : Q) ≤ b₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ * b₁ ≤ a₂ * b₂ := by
  have ha₁' : 0 ≤ a₁.num := (nonneg_iff a₁).mp ha₁
  have hb₁' : 0 ≤ b₁.num := (nonneg_iff b₁).mp hb₁
  have ha' : a₁.num * a₂.den ≤ a₂.num * a₁.den := ha
  have hb' : b₁.num * b₂.den ≤ b₂.num * b₁.den := hb
  have ha₂' : 0 ≤ a₂.num := by
    have hd1 : (0 : Int) < a₁.den := den_int_pos a₁
    have hd2 : (0 : Int) < a₂.den := den_int_pos a₂
    have h0 : 0 ≤ a₁.num * a₂.den := Int.mul_nonneg ha₁' (by omega)
    have h1 : 0 ≤ a₂.num * a₁.den := by omega
    by_cases hle : 0 ≤ a₂.num
    · exact hle
    · have hlt : a₂.num < 0 := by omega
      have : a₂.num * a₁.den < 0 := Int.mul_neg_of_neg_of_pos hlt hd1
      omega
  have hb₂' : 0 ≤ b₂.num := by
    have hd1 : (0 : Int) < b₁.den := den_int_pos b₁
    have hd2 : (0 : Int) < b₂.den := den_int_pos b₂
    have h0 : 0 ≤ b₁.num * b₂.den := Int.mul_nonneg hb₁' (by omega)
    have h1 : 0 ≤ b₂.num * b₁.den := by omega
    by_cases hle : 0 ≤ b₂.num
    · exact hle
    · have hlt : b₂.num < 0 := by omega
      have : b₂.num * b₁.den < 0 := Int.mul_neg_of_neg_of_pos hlt hd1
      omega
  change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) ≤
         (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
  have hstep1 : (a₁.num * a₂.den) * (b₁.num * b₂.den) ≤ (a₂.num * a₁.den) * (b₁.num * b₂.den) :=
    Int.mul_le_mul_of_nonneg_right ha' (Int.mul_nonneg hb₁' (by have := den_int_pos b₂; omega))
  have hstep2 : (a₂.num * a₁.den) * (b₁.num * b₂.den) ≤ (a₂.num * a₁.den) * (b₂.num * b₁.den) :=
    Int.mul_le_mul_of_nonneg_left hb' (Int.mul_nonneg ha₂' (by have := den_int_pos a₁; omega))
  have hcomb : (a₁.num * a₂.den) * (b₁.num * b₂.den) ≤ (a₂.num * a₁.den) * (b₂.num * b₁.den) :=
    Int.le_trans hstep1 hstep2
  grind

theorem divPos_le_divPos {a₁ a₂ b₁ b₂ : Q}
    (ha₁ : (0 : Q) ≤ a₁) (hb₁ : (0 : Q) < b₁) (hb₂ : (0 : Q) < b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    divPos a₁ b₁ hb₁ ≤ divPos a₂ b₂ hb₂ := by
  have ha₁' : 0 ≤ a₁.num := (nonneg_iff a₁).mp ha₁
  have hb₁' : 0 < b₁.num := (pos_iff b₁).mp hb₁
  have hb₂' : 0 < b₂.num := (pos_iff b₂).mp hb₂
  have ha' : a₁.num * a₂.den ≤ a₂.num * a₁.den := ha
  have hb' : b₂.num * b₁.den ≤ b₁.num * b₂.den := hb
  have ha₂' : 0 ≤ a₂.num := by
    have hd1 : (0 : Int) < a₁.den := den_int_pos a₁
    have hd2 : (0 : Int) < a₂.den := den_int_pos a₂
    have h0 : 0 ≤ a₁.num * a₂.den := Int.mul_nonneg ha₁' (by omega)
    have h1 : 0 ≤ a₂.num * a₁.den := by omega
    by_cases hle : 0 ≤ a₂.num
    · exact hle
    · have hlt : a₂.num < 0 := by omega
      have : a₂.num * a₁.den < 0 := Int.mul_neg_of_neg_of_pos hlt hd1
      omega
  change (a₁.num * b₁.den) * ((a₂.den * b₂.num.toNat : Nat) : Int) ≤
         (a₂.num * b₂.den) * ((a₁.den * b₁.num.toNat : Nat) : Int)
  have htn1 : (b₁.num.toNat : Int) = b₁.num := by omega
  have htn2 : (b₂.num.toNat : Int) = b₂.num := by omega
  have hstep1 : (a₁.num * a₂.den) * (b₂.num * b₁.den) ≤ (a₂.num * a₁.den) * (b₂.num * b₁.den) :=
    Int.mul_le_mul_of_nonneg_right ha' (Int.mul_nonneg (by omega) (by have := den_int_pos b₁; omega))
  have hstep2 : (a₂.num * a₁.den) * (b₂.num * b₁.den) ≤ (a₂.num * a₁.den) * (b₁.num * b₂.den) :=
    Int.mul_le_mul_of_nonneg_left hb' (Int.mul_nonneg ha₂' (by have := den_int_pos a₁; omega))
  have hcomb : (a₁.num * a₂.den) * (b₂.num * b₁.den) ≤ (a₂.num * a₁.den) * (b₁.num * b₂.den) :=
    Int.le_trans hstep1 hstep2
  rw [Int.natCast_mul, Int.natCast_mul, htn1, htn2]
  grind

theorem pow_nonneg {a : Q} (ha : (0 : Q) ≤ a) : ∀ n : Nat, (0 : Q) ≤ a.pow n
  | 0 => by change (0 : Q) ≤ 1; decide
  | n + 1 =>
    le_trans (by decide : (0 : Q) ≤ (0 : Q) * (0 : Q))
      (mul_le_mul_nonneg (le_refl 0) (le_refl 0) ha (pow_nonneg ha n))

theorem pow_pos {a : Q} (ha : (0 : Q) < a) : ∀ n : Nat, (0 : Q) < a.pow n
  | 0 => by change (0 : Q) < 1; decide
  | n + 1 => by
    have ih := pow_pos ha n
    have ha' : 0 < a.num := (pos_iff a).mp ha
    have ih' : 0 < (a.pow n).num := (pos_iff (a.pow n)).mp ih
    exact (pos_iff (a * a.pow n)).mpr (Int.mul_pos ha' ih')

theorem pow_le_pow_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hab : a ≤ b) :
    ∀ n : Nat, a.pow n ≤ b.pow n
  | 0 => le_refl 1
  | n + 1 =>
    mul_le_mul_nonneg ha (pow_nonneg ha n) hab (pow_le_pow_nonneg ha hab n)

theorem le_minQ {x a b : Q} (ha : x ≤ a) (hb : x ≤ b) : x ≤ minQ a b := by
  unfold minQ; split <;> assumption

theorem maxQ_le {x a b : Q} (ha : a ≤ x) (hb : b ≤ x) : maxQ a b ≤ x := by
  unfold maxQ; split <;> assumption

theorem lt_minQ {x a b : Q} (ha : x < a) (hb : x < b) : x < minQ a b := by
  unfold minQ; split <;> assumption

theorem minQ_le_maxQ (a b : Q) : minQ a b ≤ maxQ a b :=
  le_trans (minQ_le_left a b) (left_le_maxQ a b)

end Q

/-! ## Closed Intervals for Worst-Case Dose Propagation -/

/-- Closed rational interval `[low, high]` with proof `low ≤ high`.
    Used to propagate uncertain ingested amounts and body masses to the worst case,
    matching `science/units.js` (`interval`, `scaleInterval`, `divideIntervals`). -/
structure ClosedInterval where
  low : Q
  high : Q
  valid : low ≤ high
  deriving Repr

namespace ClosedInterval

def point (x : Q) : ClosedInterval := ⟨x, x, Q.le_refl x⟩

def mem (x : Q) (I : ClosedInterval) : Prop := I.low ≤ x ∧ x ≤ I.high

def nonneg (I : ClosedInterval) : Prop := (0 : Q) ≤ I.low

def pos (I : ClosedInterval) : Prop := (0 : Q) < I.low

instance (I : ClosedInterval) : Decidable I.nonneg :=
  inferInstanceAs (Decidable ((0 : Q) ≤ I.low))

instance (I : ClosedInterval) : Decidable I.pos :=
  inferInstanceAs (Decidable ((0 : Q) < I.low))

/-- Scaling two non-negative intervals (`activeAmount = amount * activeFraction`). -/
def scale (A F : ClosedInterval) (hA : A.nonneg) (hF : F.nonneg) : ClosedInterval :=
  ⟨A.low * F.low, A.high * F.high, Q.mul_le_mul_nonneg hA hF A.valid F.valid⟩

/-- Dividing a non-negative numerator interval by a strictly positive denominator interval
    (`dosePerBodyMass = activeAmount / bodyMass`). -/
def divPos (N D : ClosedInterval) (hN : N.nonneg) (hD : D.pos) : ClosedInterval :=
  have hD_high : (0 : Q) < D.high := Q.lt_of_lt_of_le hD D.valid
  ⟨Q.divPos N.low D.high hD_high, Q.divPos N.high D.low hD,
    Q.divPos_le_divPos hN hD_high hD N.valid D.valid⟩

/-- Soundness of interval scaling: every true product lies inside `scale A F`. -/
theorem mem_scale {a f : Q} {A F : ClosedInterval}
    (hA : A.nonneg) (hF : F.nonneg) (ha : A.mem a) (hf : F.mem f) :
    (scale A F hA hF).mem (a * f) := by
  refine ⟨?_, ?_⟩
  · exact Q.mul_le_mul_nonneg hA hF ha.1 hf.1
  · exact Q.mul_le_mul_nonneg (Q.le_trans hA ha.1) (Q.le_trans hF hf.1) ha.2 hf.2

/-- Soundness of interval division: every true dose per body mass `a / m`
    lies inside `divPos A M`, and in particular is bounded above by the worst-case bound. -/
theorem mem_divPos {a m : Q} {A M : ClosedInterval}
    (hA : A.nonneg) (hM : M.pos) (ha : A.mem a) (hm : M.mem m) :
    (divPos A M hA hM).mem (Q.divPos a m (Q.lt_of_lt_of_le hM hm.1)) := by
  have hm_pos : (0 : Q) < m := Q.lt_of_lt_of_le hM hm.1
  have hM_high : (0 : Q) < M.high := Q.lt_of_lt_of_le hM M.valid
  refine ⟨?_, ?_⟩
  · exact Q.divPos_le_divPos hA hM_high hm_pos ha.1 hm.2
  · exact Q.divPos_le_divPos (Q.le_trans hA ha.1) hm_pos hM ha.2 hm.1

/-- Worst-case dominance: the true dose per body mass can never exceed `(divPos A M).high`. -/
theorem divPos_worst_case_dominates {a m : Q} {A M : ClosedInterval}
    (hA : A.nonneg) (hM : M.pos) (ha : A.mem a) (hm : M.mem m) :
    Q.divPos a m (Q.lt_of_lt_of_le hM hm.1) ≤ (divPos A M hA hM).high :=
  (mem_divPos hA hM ha hm).2

end ClosedInterval

/-! ## Clinical Urgency Lattice -/

/-- The three clinical triage urgencies.
    Design invariant: there is intentionally NO "no action needed" level below `advice`;
    every lay poisoning inquiry ends with at least calling the poison centre. -/
inductive Urgency where
  | advice     -- First aid, then call the poison centre for advice
  | urgent     -- Call the poison centre now, even without symptoms
  | emergency  -- Call the medical emergency number (112 / 144) now
  deriving DecidableEq, Repr, BEq

namespace Urgency

def rank : Urgency → Nat
  | .advice => 0
  | .urgent => 1
  | .emergency => 2

instance : LE Urgency where le a b := a.rank ≤ b.rank
instance : LT Urgency where lt a b := a.rank < b.rank
instance (a b : Urgency) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))
instance (a b : Urgency) : Decidable (a < b) := inferInstanceAs (Decidable (a.rank < b.rank))

def max (a b : Urgency) : Urgency :=
  if a.rank ≥ b.rank then a else b

theorem le_refl (u : Urgency) : u ≤ u := Nat.le_refl _
theorem le_trans {a b c : Urgency} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Nat.le_trans h1 h2
theorem advice_le (u : Urgency) : Urgency.advice ≤ u := by cases u <;> decide
theorem le_emergency (u : Urgency) : u ≤ Urgency.emergency := by cases u <;> decide

theorem left_le_max (a b : Urgency) : a ≤ max a b := by cases a <;> cases b <;> decide
theorem right_le_max (a b : Urgency) : b ≤ max a b := by cases a <;> cases b <;> decide
theorem max_comm (a b : Urgency) : max a b = max b a := by cases a <;> cases b <;> decide
theorem max_assoc (a b c : Urgency) : max (max a b) c = max a (max b c) := by
  cases a <;> cases b <;> cases c <;> decide
theorem max_emergency_right (u : Urgency) : max u .emergency = .emergency := by cases u <;> decide
theorem max_emergency_left (u : Urgency) : max .emergency u = .emergency := by cases u <;> decide
theorem max_idemp (u : Urgency) : max u u = u := by cases u <;> decide
theorem max_mono {a₁ a₂ b₁ b₂ : Urgency} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    max a₁ b₁ ≤ max a₂ b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> first | decide | (exfalso; revert ha hb; decide)

end Urgency

/-! ## European Jurisdictions (Starting from the German-Speaking World: DACH + LI) -/

/-- The 16 German federal states (Bundesländer), matching `GERMAN_FEDERAL_STATES`
    in `web/poison_centres.js`. -/
inductive GermanFederalState where
  | badenWuerttemberg
  | bayern
  | berlin
  | brandenburg
  | bremen
  | hamburg
  | hessen
  | mecklenburgVorpommern
  | niedersachsen
  | nordrheinWestfalen
  | rheinlandPfalz
  | saarland
  | sachsen
  | sachsenAnhalt
  | schleswigHolstein
  | thueringen
  deriving DecidableEq, Repr, BEq

def GermanFederalState.all : List GermanFederalState :=
  [ .badenWuerttemberg, .bayern, .berlin, .brandenburg, .bremen, .hamburg,
    .hessen, .mecklenburgVorpommern, .niedersachsen, .nordrheinWestfalen,
    .rheinlandPfalz, .saarland, .sachsen, .sachsenAnhalt,
    .schleswigHolstein, .thueringen ]

theorem GermanFederalState.all_count : GermanFederalState.all.length = 16 := by decide

theorem GermanFederalState.mem_all (s : GermanFederalState) : s ∈ GermanFederalState.all := by
  cases s <;> simp [all]

/-- The German-speaking clinical toxicology region (DACH + Liechtenstein). -/
inductive DACHJurisdiction where
  | DE (state : Option GermanFederalState)  -- Germany (optionally with Bundesland)
  | AT                                       -- Austria
  | CH                                       -- Switzerland
  | LI                                       -- Principality of Liechtenstein
  deriving DecidableEq, Repr, BEq

/-- Complete European jurisdiction hierarchy covering ALL 32 countries in
    `data/poison_centres.json` (all 27 EU member states plus Switzerland,
    Liechtenstein, Norway, Iceland, and the United Kingdom) as first-class
    formalized clinical rule sets. -/
inductive EuropeanJurisdiction where
  | dach (j : DACHJurisdiction)
  | fi
  | se
  | no
  | dk
  | uk
  | fr
  | it
  | es
  | pt
  | pl
  | ie
  | be
  | nl
  | lu
  | is
  | cz
  | sk
  | hu
  | ee
  | lv
  | lt
  | gr
  | cy
  | mt
  | hr
  | si
  | ro
  | bg
  | euOther (isoAlpha2 : String)
  | unknown
  deriving DecidableEq, Repr, BEq

/-- Africa, Middle East, WHO/Europe, WHO/EMRO & EMEA territories formalized as first-class clinical
    rule sets alongside the 32 EU/EEA+CH+UK jurisdictions (105 jurisdictions, **137 total** —
    **100% of WHO/Europe [53/53], WHO/EMRO [22/22], and WHO/AFRO [47/47]** plus `LI`, `VA`, and
    13 EMEA territories & dependencies!). -/
inductive AmeJurisdiction where
  | za   -- South Africa (Poisons Information Helpline / AfriTox)
  | eg   -- Egypt (Ain Shams PCCAS / Cairo University PCC)
  | ma   -- Morocco (CAPM — Centre Anti Poison et de Pharmacovigilance du Maroc)
  | il   -- Israel (National Poison Information Center, Rambam Health Care Campus)
  | sa   -- Saudi Arabia (MOH 937 / Red Crescent 997)
  | ae   -- United Arab Emirates (National Ambulance 998 / DoH PDIS professionals-only)
  | tr   -- Turkey (UZEM 114 / Acil 112)
  | jo   -- Jordan (JNDPIC 109 / Emergency 911)
  | qa   -- Qatar (Sidra Qatar Poison Center 4003 1111, 09:00–01:00 / Emergency 999)
  | om   -- Oman (Emergency 9999 / MOH 2444 1999)
  | tn   -- Tunisia (CAMU CAP Tunis 71 335 500 / SAMU 190)
  | dz   -- Algeria (CAP CHU Bab El Oued 021 97 98 98 / Protection Civile 14)
  | ke   -- Kenya (KNH Poison Information Centre 0800 720021 / Emergency 999 & 112)
  | gh   -- Ghana (GHS Poison Control Centre / Ambulance 193 & 112)
  | ng   -- Nigeria (NCC/NEMSAS Emergency 112)
  | et   -- Ethiopia (Ambulance 907 / Emergency 911)
  | kw   -- Kuwait (Poison Control Center 1804774 / Emergency 112)
  | bh   -- Bahrain (Emergency 999)
  | lb   -- Lebanon (Red Cross 140 / USJ & AUBMC Poison Support)
  | ir   -- Iran (EMS 115 / DPIC 190 & 1490)
  | sn   -- Senegal (SAMU 1515 / CAP Dakar)
  | zw   -- Zimbabwe (Ambulance 994 / DaTIS Parirenyatwa)
  | tz   -- Tanzania (Emergency 112)
  | sd   -- Sudan (Emergency 999)
  | rs   -- Serbia (VMA National Poison Control Center 011 3608 440 / Ambulance 194)
  | ua   -- Ukraine (Ambulance 103 / Emergency 112)
  | al   -- Albania (Ambulance 127 / Emergency 112)
  | ge   -- Georgia (Unified Emergency 112)
  | ba   -- Bosnia and Herzegovina (Ambulance 124 / 112)
  | mk   -- North Macedonia (Ambulance 194 / 112)
  | me   -- Montenegro (Ambulance 124 / 112)
  | md   -- Moldova (Unified 112)
  | am   -- Armenia (Ambulance 103 / 911 / 112)
  | az   -- Azerbaijan (Ambulance 103 / 112)
  | iq   -- Iraq (Ambulance 122)
  | ps   -- Palestine (PRCS 101 / An-Najah PCDIC 1800 500 000)
  | ug   -- Uganda (Emergency 999 / 112)
  | rw   -- Rwanda (SAMU 912 / 112)
  | cm   -- Cameroon (SAMU 119 / 112)
  | ci   -- Côte d'Ivoire (SAMU 185)
  | na   -- Namibia (Universal Mobile 112)
  | bw   -- Botswana (Ambulance 997 / 911)
  | mu   -- Mauritius (SAMU 114 / 999)
  | ad   -- Andorra (SUM Medical Emergency 116 / 112)
  | mc   -- Monaco (Sapeurs-Pompiers Medical Emergency 18 / 112)
  | sm   -- San Marino (Medical Emergency 118 / 112)
  | by   -- Belarus (Ambulance 103 / 112)
  | ly   -- Libya (Ambulance 193 / Unified 1515 / EMSC 1412)
  | sy   -- Syria (Ambulance 110; 112 is Police!)
  | ye   -- Yemen (Ambulance 191 / WHO-EU Aden 195)
  | zm   -- Zambia (Ambulance 992 / 991 / 112)
  | mz   -- Mozambique (Ambulance 198 / 112)
  | ao   -- Angola (Emergency 112 / 115 + WHO-listed CIMETOX Malanje)
  | mg   -- Madagascar (Ambulance 118 / 112)
  | mw   -- Malawi (Ambulance 998 / 997)
  | ml   -- Mali (Medical Emergency 15 / 112)
  | bj   -- Benin (SAMU 112)
  | cv   -- Cabo Verde (Medical Emergency 130 / 112)
  | ru   -- Russia (Ambulance 103 / Unified 112)
  | va   -- Vatican City (Medical Emergency 118 / 112)
  | cd   -- Democratic Republic of the Congo (Emergency 112 / Hospital ED fallback)
  | cg   -- Republic of the Congo (Fire/Rescue 118 / Hospital ED fallback)
  | bf   -- Burkina Faso (Sapeurs-Pompiers Ambulance 18 / 112)
  | ne   -- Niger (Ambulance 15 / Fire 18)
  | td   -- Chad (N'Djamena Ambulance 2251-4242 / Fire 18)
  | tg   -- Togo (Ambulance 8200 / Fire 118)
  | sl   -- Sierra Leone (NEMS Ambulance 117 / 999)
  | lr   -- Liberia (Emergency 911 / MOH Ambulance 5888)
  | gn   -- Guinea (Ambulance 442 020 / Fire 1717)
  | gm   -- The Gambia (Medical Emergency 116 / 117)
  | mr   -- Mauritania (Ambulance 118)
  | ga   -- Gabon (SAMU 1300 / Samu Social 1488)
  | so   -- Somalia (Aamin Ambulance 999 / Somali Red Crescent 446)
  | gw   -- Guinea-Bissau (Emergency 112 / 119)
  | gq   -- Equatorial Guinea (Emergency 112 / 115)
  | cf   -- Central African Republic (Bangui Ambulance 1220 / Hospital ED fallback)
  | ss   -- South Sudan (Emergency 999)
  | er   -- Eritrea (Ambulance 114)
  | dj   -- Djibouti (Ambulance 19 / Fire 18)
  | bi   -- Burundi (Emergency 112 / Red Cross 109)
  | ls   -- Lesotho (Ambulance 122 / 112; 123 is Police!)
  | sz   -- Eswatini (EMS Ambulance 977 / 999)
  | sc   -- Seychelles (Ambulance 151 / 999)
  | km   -- Comoros (Dispatch 17 / Ambulance 772-03-73)
  | st   -- São Tomé and Príncipe (Universal Emergency 112)
  | kz   -- Kazakhstan (WHO/Europe: Ambulance 103 / Unified 112)
  | xk   -- Kosovo (Ambulance 194 / Unified 112)
  | fo   -- Faroe Islands (Emergency 112 / On-call 1870 / Danish Giftlinjen +45 82 12 12 12)
  | gl   -- Greenland (Universal Emergency 112)
  | gi   -- Gibraltar (Emergency 999 / 112 + GHA 111)
  | je   -- Jersey (Emergency 999 / 112; NO UK NHS 111!)
  | gg   -- Guernsey (Emergency 999 / 112; NO UK NHS 111!)
  | im   -- Isle of Man (Emergency 999 / 112; NO UK NHS 111!)
  | ax   -- Åland Islands (Emergency 112 + HUS Myrkytystietokeskus)
  | sj   -- Svalbard and Jan Mayen (Medical 113 / Police 112 + Norwegian Giftinformasjonen)
  | re   -- Réunion (SAMU 15 / 112 + CAPTV Marseille +33 4 91 75 25 25)
  | yt   -- Mayotte (SAMU 15 / 112 + CAPTV Marseille +33 4 91 75 25 25)
  | sh   -- Saint Helena, Ascension & Tristan da Cunha (Ambulance 911 / Police & Fire 999)
  | eh   -- Western Sahara (Civil Protection 15 / 150 / 112)
  | uz   -- Uzbekistan (WHO/Europe: Ambulance 103 / Unified 112)
  | kg   -- Kyrgyzstan (WHO/Europe: Ambulance 103 / Unified 112)
  | tj   -- Tajikistan (WHO/Europe: Ambulance 103 / Unified 112)
  | tm   -- Turkmenistan (WHO/Europe: Ambulance 103 / Unified 112)
  | af   -- Afghanistan (WHO/EMRO: Ambulance 102 / 112)
  | pk   -- Pakistan (WHO/EMRO: Rescue 1122 / Edhi 115; 15 is Police!)
  | ameOther (isoAlpha2 : String)
  deriving DecidableEq, Repr, BEq

/-- Asia-Pacific (`APAC`) jurisdictions formalized one-by-one with deep national clinical
    toxicology protocols (starting with Australia `AU`). -/
inductive ApacJurisdiction where
  | au   -- Australia (Poisons Information Centre 13 11 26 / Triple Zero 000 / ANZCOR / MJA 2020)
  | nz   -- New Zealand (National Poisons Centre 0800 764 766 / Emergency 111 / TOXINZ)
  | jp   -- Japan (JPIC Osaka 072-727-2499 24/7 & Tsukuba 029-852-9999 09:00–21:00 / Ambulance 119)
  | kr   -- South Korea (Ambulance/Fire 119 / SeoulPCC 1855-2221 09:00–17:00)
  | cn   -- China (Ambulance 120 / China CDC National Poison Control Center 010-83132345)
  | tw   -- Taiwan (Ambulance/Fire 119 / PCC-Taiwan Taipei VGH 02-2871-7121 24/7)
  | hk   -- Hong Kong (Emergency 999 / HKPIC clinicians-only)
  | mo   -- Macao (Emergency 999)
  | mn   -- Mongolia (Ambulance 103)
  | kp   -- North Korea (Emergency 119)
  | in_  -- India (Ambulance 108 / 112 / AIIMS NPIC 1800-116-117 24/7)
  | lk   -- Sri Lanka (Suwa Seriya 1990 / Colombo NPIC 011-2686143)
  | bd   -- Bangladesh (Emergency 999 / Shastho Batayon 16263)
  | np   -- Nepal (Ambulance 102)
  | bt   -- Bhutan (Ambulance 112; 113 Police, 110 Fire)
  | mv   -- Maldives (Ambulance 102; 119 Police!)
  | sg   -- Singapore (SCDF Ambulance/Fire 995; 999 is Police!)
  | my   -- Malaysia (Emergency 999 / USM Pusat Racun Negara 1-800-88-8099)
  | th   -- Thailand (EMS 1669 / Ramathibodi Poison Center 1367 24/7)
  | vn   -- Vietnam (Ambulance 115 / Bach Mai PCC Hanoi +84 243 869 7501 24/7)
  | ph   -- Philippines (Emergency 911 / UP-PGH NPMCC +63 2 8524-1078)
  | id_  -- Indonesia (Ambulance 119 / 112 / BPOM SIKerNas 1500 533)
  | mm   -- Myanmar (Ambulance 192)
  | kh   -- Cambodia (Ambulance 119)
  | la   -- Laos (Ambulance 1195)
  | bn   -- Brunei (Ambulance 991; 993 Police)
  | tl   -- Timor-Leste (Medical/Ambulance 110 / 112)
  | pg   -- Papua New Guinea (St John Ambulance 111)
  | fj   -- Fiji (Ambulance 911 / NFA 910)
  | sb   -- Solomon Islands (Emergency 911 / 999)
  | vu   -- Vanuatu (Vila Central Hospital 112 / ProMedical 115)
  | ws   -- Samoa (SFESA 911)
  | to_  -- Tonga (Medical/Ambulance 933 / 911)
  | ki   -- Kiribati (Ambulance 994; 992 Police, 993 Fire)
  | fm   -- Federated States of Micronesia (Emergency 911)
  | mh   -- Marshall Islands (Emergency 911 / Majuro Ambulance 625-4142)
  | pw   -- Palau (Emergency 911)
  | nr   -- Nauru (Ambulance 111; 110 Police, 112 Fire)
  | tv   -- Tuvalu (Emergency 911)
  | apacOther (isoAlpha2 : String)
  deriving DecidableEq, Repr, BEq

/-- Americas (`AMER` / WHO PAHO) jurisdictions formalized carefully country-by-country
    with deep national clinical toxicology protocols (starting with United States `US`). -/
inductive AmerJurisdiction where
  | us   -- United States (Emergency 911 / Poison Help 1-800-222-1222 / Battery 1-800-498-8666 / 988)
  | ca   -- Canada (Emergency 911 / 1-844-POISON-X 1-844-764-7669 / Québec CAPQ 1-800-463-5060 / 988)
  | mx   -- Mexico (Emergency 911 / SINTOX 800 009 2800 / Línea de la Vida 800 911 2000)
  | cr   -- Costa Rica (Emergency 911 / CNCI 800-INTOXICA 800-4686-9422)
  | pa   -- Panama (Emergency 911 / CIIMET-CIAT +507 523-4948)
  | gt   -- Guatemala (Bomberos 123 / 122 / Cruz Roja 125 / CIAT-USAC 1-801-0029-832)
  | sv   -- El Salvador (SEM Ambulance 132 / 911)
  | hn   -- Honduras (Emergency 911 / Cruz Roja 195)
  | ni   -- Nicaragua (Cruz Roja Ambulance 128; 118 Police, 115 Fire!)
  | cu   -- Cuba (Ambulance 104 / CENATOX 7260-1230; 106 Police, 105 Fire!)
  | do_  -- Dominican Republic (Emergency 911)
  | ht   -- Haiti (Ambulance 116 / 118; 114 Police!)
  | br   -- Brazil (SAMU 192 / ANVISA Disque-Intoxicação 0800 722 6001 / CVV 188; 190 Police!)
  | ar   -- Argentina (SAME 107 / 911 / CNI Hospital Posadas 0800-333-0160)
  | cl   -- Chile (SAMU 131 / CITUC 22 635 3800; 133 Carabineros Police, 132 Fire!)
  | uy   -- Uruguay (Emergency 911 / CIAT 1722)
  | py   -- Paraguay (SEME 141 / 911 / CNTOX 021 220 418)
  | co   -- Colombia (Unified 123 / Ambulance 125 / Línea Nacional de Toxicología 018000 916012)
  | pe   -- Peru (SAMU 106 / CICOTOX 0800-1-3040; 105 Police, 116 Fire!)
  | ec   -- Ecuador (ECU 911 / CIATOX 1800 836 366)
  | bo   -- Bolivia (Ambulance 118 / 165; 110 Police, 119 Fire!)
  | ve   -- Venezuela (VEN 911 / CIATOX UCV 0212 605 2686)
  | amerOther (isoAlpha2 : String)
  deriving DecidableEq, Repr, BEq

end ToxRules
