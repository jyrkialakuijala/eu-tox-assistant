import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Indonesia

/-!
# Cambodian Clinical Emergency Toxicology Rules (`KH` — Ambulance `119`)

Formalizes clinical emergency routing for Cambodia (`119`), adulterated rice-wine methanol
invariants, and **Khmer (`km`) Clause-Bounded Negation Safety (`nov` = *នៅ* "still")** —
79th language!
-/

namespace ToxRules.Cambodia

open ToxRules.Routing
open ToxRules.Indonesia

theorem kh_routing_119_and_methanol_invariants :
    directoryKH.medicalEmergencyNumber = "119" ∧
    "119" ∈ allowedNumberDigits (some directoryKH) ∧
    triageOplosanMethanol.waitForVisualLossBeforeAntidote = false := by
  decide

/-! ## Khmer (`km`) Clause-Bounded Negation Safety (`nov` = *នៅ* "still") -/

def khmerNegators : List String :=
  [ "te", "tei", "min", "ot", "kom", "kmean" ]

def checkKhmerNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ khmerNegators then some token else none
  else none

def khmerNegatorInClause (prefixTokens : List String) : Option String :=
  match checkKhmerNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkKhmerNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkKhmerNegatorAt prefixTokens 3

/-- Safety theorem (79th language): Affirmative Khmer `"nov"` (*នៅ* = "still") NEVER negates. -/
theorem khmer_nov_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ khmerNegators) :
    khmerNegatorInClause (xs ++ ["nov"]) = none := by
  have h1 : checkKhmerNegatorAt (xs ++ ["nov"]) 1 = none := by
    unfold checkKhmerNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["nov"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["nov"])[(xs ++ ["nov"]).length - 1] = "nov" := by
      simp [List.getElem_append_right]
    have hnv : "nov" ∉ khmerNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkKhmerNegatorAt (xs ++ ["nov"]) d = none := by
    intro d hd
    unfold checkKhmerNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["nov"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["nov"])[(xs ++ ["nov"]).length - d] =
                  xs[(xs ++ ["nov"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["nov"]).length - d] ∉ khmerNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [khmerNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem khmer_negation_examples :
    khmerNegatorInClause ["kmeang", "nov"] = none ∧
    khmerNegatorInClause ["kmeang", "min"] = some "min" := by
  decide

end ToxRules.Cambodia
