import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Belarusian Clinical Emergency Toxicology Rules (`BY` — Ambulance `103` / `112`)

Formalizes emergency routing (`103` / `112`) and **Belarusian (`be`) Clause-Bounded Negation
Safety (`yashche` = *яшчэ* "still")** — 48th language!
-/

namespace ToxRules.Belarus

open ToxRules.Routing

theorem by_routing_103_invariants :
    directoryBY.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryBY) ∧
    "112" ∈ allowedNumberDigits (some directoryBY) := by
  decide

/-! ## Belarusian (`be`) Clause-Bounded Negation Safety (`yashche` = *яшчэ* "still") -/

def belarusianNegators : List String :=
  [ "ne", "ni", "nikoli", "nyama", "bez", "nichoha" ]

def checkBelarusianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ belarusianNegators then some token else none
  else none

def belarusianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkBelarusianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkBelarusianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkBelarusianNegatorAt prefixTokens 3

/-- Safety theorem (48th language): Belarusian `"yashche"` (*яшчэ* = "still") NEVER negates. -/
theorem belarusian_yashche_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ belarusianNegators) :
    belarusianNegatorInClause (xs ++ ["yashche"]) = none := by
  have h1 : checkBelarusianNegatorAt (xs ++ ["yashche"]) 1 = none := by
    unfold checkBelarusianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["yashche"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["yashche"])[(xs ++ ["yashche"]).length - 1] = "yashche" := by
      simp [List.getElem_append_right]
    have hnv : "yashche" ∉ belarusianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkBelarusianNegatorAt (xs ++ ["yashche"]) d = none := by
    intro d hd
    unfold checkBelarusianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["yashche"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["yashche"])[(xs ++ ["yashche"]).length - d] =
                  xs[(xs ++ ["yashche"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["yashche"]).length - d] ∉ belarusianNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [belarusianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem belarusian_negation_examples :
    belarusianNegatorInClause ["yon", "yashche"] = none ∧
    belarusianNegatorInClause ["yon", "ne"] = some "ne" := by
  decide

end ToxRules.Belarus
