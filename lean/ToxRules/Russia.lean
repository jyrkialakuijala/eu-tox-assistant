import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Russian Clinical Emergency Toxicology Rules (`RU` — Ambulance `103` / `112`)

Formalizes clinical emergency routing for Russia (`103` / `112`) and **Russian (`ru`)
Clause-Bounded Negation Safety (`eshche` = *ещё* "still")** — 51st language!
-/

namespace ToxRules.Russia

open ToxRules.Routing

theorem ru_routing_103_invariants :
    directoryRU.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryRU) ∧
    "112" ∈ allowedNumberDigits (some directoryRU) := by
  decide

/-! ## Russian (`ru`) Clause-Bounded Negation Safety (`eshche` = *ещё* "still") -/

def russianNegators : List String :=
  [ "net", "ne", "ni", "nikogda", "bez", "nichego" ]

def checkRussianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ russianNegators then some token else none
  else none

def russianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkRussianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkRussianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkRussianNegatorAt prefixTokens 3

/-- Safety theorem (51st language): Russian `"eshche"` (*ещё* = "still") NEVER negates a red flag. -/
theorem russian_eshche_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ russianNegators) :
    russianNegatorInClause (xs ++ ["eshche"]) = none := by
  have h1 : checkRussianNegatorAt (xs ++ ["eshche"]) 1 = none := by
    unfold checkRussianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["eshche"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["eshche"])[(xs ++ ["eshche"]).length - 1] = "eshche" := by
      simp [List.getElem_append_right]
    have hnv : "eshche" ∉ russianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkRussianNegatorAt (xs ++ ["eshche"]) d = none := by
    intro d hd
    unfold checkRussianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["eshche"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["eshche"])[(xs ++ ["eshche"]).length - d] =
                  xs[(xs ++ ["eshche"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["eshche"]).length - d] ∉ russianNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [russianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem russian_negation_examples :
    russianNegatorInClause ["rebenok", "eshche"] = none ∧
    russianNegatorInClause ["rebenok", "ne"] = some "ne" := by
  decide

end ToxRules.Russia
