import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Albanian Clinical Emergency Toxicology Rules (`AL` — Ambulance `127` / `112`)

Formalizes emergency routing (`127` / `112`) and **Albanian (`sq`) Clause-Bounded
Negation Safety (`ende` = "still")** — 39th language!
-/

namespace ToxRules.Albania

open ToxRules.Routing

theorem al_routing_127_invariants :
    directoryAL.medicalEmergencyNumber = "127" ∧
    "127" ∈ allowedNumberDigits (some directoryAL) ∧
    "112" ∈ allowedNumberDigits (some directoryAL) := by
  decide

/-! ## Albanian (`sq`) Clause-Bounded Negation Safety (`ende` = "still") -/

def albanianNegators : List String :=
  [ "nuk", "s", "jo", "kurre", "asnje", "pa", "as" ]

def checkAlbanianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ albanianNegators then some token else none
  else none

def albanianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkAlbanianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkAlbanianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkAlbanianNegatorAt prefixTokens 3

/-- Safety theorem (39th language): Albanian `"ende"` ("still") NEVER negates a red flag. -/
theorem albanian_ende_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ albanianNegators) :
    albanianNegatorInClause (xs ++ ["ende"]) = none := by
  have h1 : checkAlbanianNegatorAt (xs ++ ["ende"]) 1 = none := by
    unfold checkAlbanianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ende"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ende"])[(xs ++ ["ende"]).length - 1] = "ende" := by
      simp [List.getElem_append_right]
    have hnv : "ende" ∉ albanianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkAlbanianNegatorAt (xs ++ ["ende"]) d = none := by
    intro d hd
    unfold checkAlbanianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ende"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ende"])[(xs ++ ["ende"]).length - d] = xs[(xs ++ ["ende"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ende"]).length - d] ∉ albanianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [albanianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem albanian_negation_examples :
    albanianNegatorInClause ["ai", "eshte", "ende"] = none ∧
    albanianNegatorInClause ["ai", "nuk", "eshte"] = some "nuk" := by
  decide

end ToxRules.Albania
