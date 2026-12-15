import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Azerbaijani Clinical Emergency Toxicology Rules (`AZ` — Ambulance `103` / `112`)

Formalizes emergency routing (`103` / `112`) and **Azerbaijani (`az`) Clause-Bounded
Negation Safety (`hele` = *hələ* "still")** — 43rd language!
-/

namespace ToxRules.Azerbaijan

open ToxRules.Routing

theorem az_routing_103_invariants :
    directoryAZ.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryAZ) ∧
    "112" ∈ allowedNumberDigits (some directoryAZ) := by
  decide

def azerbaijaniNegators : List String :=
  [ "deyil", "yox", "yoxdur", "xeyr", "hec", "esla", "olmadan" ]

def checkAzerbaijaniNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ azerbaijaniNegators then some token else none
  else none

def azerbaijaniNegatorInClause (prefixTokens : List String) : Option String :=
  match checkAzerbaijaniNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkAzerbaijaniNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkAzerbaijaniNegatorAt prefixTokens 3

/-- Safety theorem (43rd language): Azerbaijani `"hele"` (*hələ* = "still") NEVER negates. -/
theorem azerbaijani_hele_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ azerbaijaniNegators) :
    azerbaijaniNegatorInClause (xs ++ ["hele"]) = none := by
  have h1 : checkAzerbaijaniNegatorAt (xs ++ ["hele"]) 1 = none := by
    unfold checkAzerbaijaniNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["hele"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["hele"])[(xs ++ ["hele"]).length - 1] = "hele" := by
      simp [List.getElem_append_right]
    have hnv : "hele" ∉ azerbaijaniNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkAzerbaijaniNegatorAt (xs ++ ["hele"]) d = none := by
    intro d hd
    unfold checkAzerbaijaniNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["hele"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["hele"])[(xs ++ ["hele"]).length - d] = xs[(xs ++ ["hele"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["hele"]).length - d] ∉ azerbaijaniNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [azerbaijaniNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem azerbaijani_negation_examples :
    azerbaijaniNegatorInClause ["xeste", "hele"] = none ∧
    azerbaijaniNegatorInClause ["hussuz", "deyil"] = some "deyil" := by
  decide

end ToxRules.Azerbaijan
