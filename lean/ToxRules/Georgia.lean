import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Georgian Clinical Emergency Toxicology Rules (`GE` — Unified Emergency `112`)

Formalizes emergency routing (`112`) and **Georgian (`ka`) Clause-Bounded Negation
Safety (`kidev` = *კიდევ* "still")** — 40th language!
-/

namespace ToxRules.Georgia

open ToxRules.Routing

theorem ge_routing_112_invariants :
    directoryGE.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryGE) := by
  decide

/-! ## Georgian (`ka`) Clause-Bounded Negation Safety (`kidev` = *კიდევ* "still") -/

def georgianNegators : List String :=
  [ "ar", "ara", "ver", "arasodes", "aravin", "gareshe" ]

def checkGeorgianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ georgianNegators then some token else none
  else none

def georgianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkGeorgianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkGeorgianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkGeorgianNegatorAt prefixTokens 3

/-- Safety theorem (40th language!): Georgian `"kidev"` (*კიდევ* = "still") NEVER negates. -/
theorem georgian_kidev_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ georgianNegators) :
    georgianNegatorInClause (xs ++ ["kidev"]) = none := by
  have h1 : checkGeorgianNegatorAt (xs ++ ["kidev"]) 1 = none := by
    unfold checkGeorgianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["kidev"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["kidev"])[(xs ++ ["kidev"]).length - 1] = "kidev" := by
      simp [List.getElem_append_right]
    have hnv : "kidev" ∉ georgianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkGeorgianNegatorAt (xs ++ ["kidev"]) d = none := by
    intro d hd
    unfold checkGeorgianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["kidev"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["kidev"])[(xs ++ ["kidev"]).length - d] = xs[(xs ++ ["kidev"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["kidev"]).length - d] ∉ georgianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [georgianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem georgian_negation_examples :
    georgianNegatorInClause ["is", "kidev"] = none ∧
    georgianNegatorInClause ["is", "ar", "aris"] = some "ar" := by
  decide

end ToxRules.Georgia
