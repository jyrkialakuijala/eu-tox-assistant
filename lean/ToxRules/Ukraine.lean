import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Ukrainian Clinical Emergency Toxicology Rules (`UA` — Ambulance `103` / `112`)

Formalizes emergency routing (`103` / `112`) and **Ukrainian (`uk`) Clause-Bounded
Negation Safety (`shche` = *ще* "still")** — 38th language!
-/

namespace ToxRules.Ukraine

open ToxRules.Routing

theorem ua_routing_103_invariants :
    directoryUA.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryUA) ∧
    "112" ∈ allowedNumberDigits (some directoryUA) := by
  decide

/-! ## Ukrainian (`uk`) Clause-Bounded Negation Safety (`shche` = *ще* "still") -/

def ukrainianNegators : List String :=
  [ "ne", "ni", "nikoly", "zhodnoho", "bez", "nemaie" ]

def checkUkrainianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ ukrainianNegators then some token else none
  else none

def ukrainianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkUkrainianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkUkrainianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkUkrainianNegatorAt prefixTokens 3

/-- Safety theorem (38th language): Ukrainian `"shche"` (*ще* = "still") NEVER negates. -/
theorem ukrainian_shche_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ ukrainianNegators) :
    ukrainianNegatorInClause (xs ++ ["shche"]) = none := by
  have h1 : checkUkrainianNegatorAt (xs ++ ["shche"]) 1 = none := by
    unfold checkUkrainianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["shche"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["shche"])[(xs ++ ["shche"]).length - 1] = "shche" := by
      simp [List.getElem_append_right]
    have hnv : "shche" ∉ ukrainianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkUkrainianNegatorAt (xs ++ ["shche"]) d = none := by
    intro d hd
    unfold checkUkrainianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["shche"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["shche"])[(xs ++ ["shche"]).length - d] = xs[(xs ++ ["shche"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["shche"]).length - d] ∉ ukrainianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [ukrainianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem ukrainian_negation_examples :
    ukrainianNegatorInClause ["vin", "vse", "shche"] = none ∧
    ukrainianNegatorInClause ["vin", "ne"] = some "ne" := by
  decide

end ToxRules.Ukraine
