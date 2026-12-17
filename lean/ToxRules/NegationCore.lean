/-!
# Shared Parameterized 3-Token Clause-Window Negation Engine (`NegationCore`)

Provides a single reusable, formally verified 3-token clause-bounded negation checker and
universal non-negation theorem (`word_outside_negators_never_negates`), eliminating boilerplate
across language modules and ensuring all 87 languages prove full 3-token clause-window safety
(not merely set non-membership).
-/

namespace ToxRules.NegationCore

/-- Check whether the token at `distance` (`1`-indexed from the end of `prefixTokens`)
    belongs to `negators`. -/
def checkClauseNegatorAt (negators : List String) (prefixTokens : List String) (distance : Nat) :
    Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ negators then some token else none
  else none

/-- Search up to 3 tokens preceding a matched red-flag phrase within the same clause. -/
def clauseNegatorIn (negators : List String) (prefixTokens : List String) : Option String :=
  match checkClauseNegatorAt negators prefixTokens 1 with
  | some t => some t
  | none =>
    match checkClauseNegatorAt negators prefixTokens 2 with
    | some t => some t
    | none => checkClauseNegatorAt negators prefixTokens 3

/-- **Universal Clause-Window Non-Negation Master Theorem**:
    For ANY language negator list `negators`, ANY continuity word `w ∉ negators` (e.g. "still",
    "toujou", "gueteri", "raq"), and ANY negator-free prefix `xs`, appending `w` to `xs` NEVER
    triggers negation in the 3-token clause window! -/
theorem word_outside_negators_never_negates
    (negators : List String) (w : String) (hw : w ∉ negators)
    (xs : List String) (hNoNeg : ∀ t ∈ xs, t ∉ negators) :
    clauseNegatorIn negators (xs ++ [w]) = none := by
  have h1 : checkClauseNegatorAt negators (xs ++ [w]) 1 = none := by
    unfold checkClauseNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ [w]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ [w])[(xs ++ [w]).length - 1] = w := by
      simp [List.getElem_append_right]
    simp only [hget, hw, ↓reduceIte]
  have hge2 : ∀ d, d ≥ 2 → checkClauseNegatorAt negators (xs ++ [w]) d = none := by
    intro d hd
    unfold checkClauseNegatorAt
    split
    · next h =>
      have hlt : (xs ++ [w]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ [w])[(xs ++ [w]).length - d] = xs[(xs ++ [w]).length - d] :=
        List.getElem_append_left hlt
      have hmem : xs[(xs ++ [w]).length - d] ∈ xs := List.getElem_mem hlt
      simp only [hget, hNoNeg _ hmem, ↓reduceIte]
    · rfl
  simp [clauseNegatorIn, h1, hge2 2 (by omega), hge2 3 (by omega)]

end ToxRules.NegationCore
