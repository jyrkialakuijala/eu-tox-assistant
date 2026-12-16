import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Tajik Clinical Emergency Toxicology Rules (`TJ` — WHO/Europe: Ambulance `103` / `112`)

Formalizes clinical emergency routing for Tajikistan (`103` / `112`, WHO European Region) and
**Tajik (`tg`) Clause-Bounded Negation Safety (`hanuz` = *ҳанӯз* "still")** — 63rd language!
-/

namespace ToxRules.Tajikistan

open ToxRules.Routing

theorem tj_routing_103_invariants :
    directoryTJ.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryTJ) ∧
    "112" ∈ allowedNumberDigits (some directoryTJ) := by
  decide

/-! ## Tajik (`tg`) Clause-Bounded Negation Safety (`hanuz` = *ҳанӯз* "still") -/

def tajikNegators : List String :=
  [ "ne", "na", "nest", "hech", "be", "nadorad" ]

def checkTajikNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ tajikNegators then some token else none
  else none

def tajikNegatorInClause (prefixTokens : List String) : Option String :=
  match checkTajikNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkTajikNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkTajikNegatorAt prefixTokens 3

/-- Safety theorem (63rd language): Tajik `"hanuz"` (*ҳанӯз* = "still") NEVER negates. -/
theorem tajik_hanuz_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ tajikNegators) :
    tajikNegatorInClause (xs ++ ["hanuz"]) = none := by
  have h1 : checkTajikNegatorAt (xs ++ ["hanuz"]) 1 = none := by
    unfold checkTajikNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["hanuz"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["hanuz"])[(xs ++ ["hanuz"]).length - 1] = "hanuz" := by
      simp [List.getElem_append_right]
    have hnv : "hanuz" ∉ tajikNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkTajikNegatorAt (xs ++ ["hanuz"]) d = none := by
    intro d hd
    unfold checkTajikNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["hanuz"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["hanuz"])[(xs ++ ["hanuz"]).length - d] =
                  xs[(xs ++ ["hanuz"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["hanuz"]).length - d] ∉ tajikNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [tajikNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem tajik_negation_examples :
    tajikNegatorInClause ["kudak", "hanuz"] = none ∧
    tajikNegatorInClause ["kudak", "nest"] = some "nest" := by
  decide

end ToxRules.Tajikistan
