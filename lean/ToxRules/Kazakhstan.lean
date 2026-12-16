import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Kazakhstani Clinical Emergency Toxicology Rules (`KZ` — Ambulance `103` / `112`)

Formalizes clinical emergency routing for transcontinental Kazakhstan (`103` / `112`) and
**Kazakh (`kk`) Clause-Bounded Negation Safety (`ali` = *әлі* "still")** — 57th language!
-/

namespace ToxRules.Kazakhstan

open ToxRules.Routing

theorem kz_routing_103_invariants :
    directoryKZ.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryKZ) ∧
    "112" ∈ allowedNumberDigits (some directoryKZ) := by
  decide

/-! ## Kazakh (`kk`) Clause-Bounded Negation Safety (`ali` = *әлі* "still") -/

def kazakhNegators : List String :=
  [ "zhoq", "emes", "eshqashan", "siz", "eshnarse" ]

def checkKazakhNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ kazakhNegators then some token else none
  else none

def kazakhNegatorInClause (prefixTokens : List String) : Option String :=
  match checkKazakhNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkKazakhNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkKazakhNegatorAt prefixTokens 3

/-- Safety theorem (57th language): Kazakh `"ali"` (*әлі* = "still") NEVER negates a red flag. -/
theorem kazakh_ali_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ kazakhNegators) :
    kazakhNegatorInClause (xs ++ ["ali"]) = none := by
  have h1 : checkKazakhNegatorAt (xs ++ ["ali"]) 1 = none := by
    unfold checkKazakhNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ali"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ali"])[(xs ++ ["ali"]).length - 1] = "ali" := by
      simp [List.getElem_append_right]
    have hnv : "ali" ∉ kazakhNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkKazakhNegatorAt (xs ++ ["ali"]) d = none := by
    intro d hd
    unfold checkKazakhNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ali"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ali"])[(xs ++ ["ali"]).length - d] =
                  xs[(xs ++ ["ali"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ali"]).length - d] ∉ kazakhNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [kazakhNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem kazakh_negation_examples :
    kazakhNegatorInClause ["bala", "ali"] = none ∧
    kazakhNegatorInClause ["bala", "emes"] = some "emes" := by
  decide

end ToxRules.Kazakhstan
