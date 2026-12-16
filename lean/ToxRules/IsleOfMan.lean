import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Manx Clinical Emergency Toxicology Rules (`IM` — `999` / `112`, NO UK NHS `111`)

Formalizes clinical emergency routing for the Isle of Man (`999` / `112`, Noble's Hospital ED,
explicitly excluding UK `NHS 111`) and **Manx (`gv`) Clause-Bounded Negation Safety (`foast` =
"still")** — **60th verified language**!
-/

namespace ToxRules.IsleOfMan

open ToxRules.Routing

theorem im_routing_999_excludes_111 :
    directoryIM.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryIM) ∧
    "112" ∈ allowedNumberDigits (some directoryIM) ∧
    "111" ∉ allowedNumberDigits (some directoryIM) := by
  decide

/-! ## Manx (`gv`) Clause-Bounded Negation Safety (`foast` = "still") -/

def manxNegators : List String :=
  [ "cha", "nagh", "dyn", "gyn", "erbee" ]

def checkManxNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ manxNegators then some token else none
  else none

def manxNegatorInClause (prefixTokens : List String) : Option String :=
  match checkManxNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkManxNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkManxNegatorAt prefixTokens 3

/-- Safety theorem (60th language): Manx `"foast"` ("still") NEVER negates a red flag. -/
theorem manx_foast_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ manxNegators) :
    manxNegatorInClause (xs ++ ["foast"]) = none := by
  have h1 : checkManxNegatorAt (xs ++ ["foast"]) 1 = none := by
    unfold checkManxNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["foast"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["foast"])[(xs ++ ["foast"]).length - 1] = "foast" := by
      simp [List.getElem_append_right]
    have hnv : "foast" ∉ manxNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkManxNegatorAt (xs ++ ["foast"]) d = none := by
    intro d hd
    unfold checkManxNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["foast"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["foast"])[(xs ++ ["foast"]).length - d] =
                  xs[(xs ++ ["foast"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["foast"]).length - d] ∉ manxNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [manxNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem manx_negation_examples :
    manxNegatorInClause ["paitchey", "foast"] = none ∧
    manxNegatorInClause ["paitchey", "cha"] = some "cha" := by
  decide

end ToxRules.IsleOfMan
