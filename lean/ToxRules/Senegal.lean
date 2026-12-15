import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Senegalese Clinical Emergency Toxicology Rules (`SN` — SAMU `1515` / CAP Dakar)

Formalizes clinical emergency toxicology rules for Senegal (SAMU National `1515`, Centre
Antipoison Dakar `+221 33 825 70 18`, West African *Echis* 20WBCT & OP/paraffin invariants)
plus **Wolof (`wo`) `"ba tey"` ("still") negation safety** — 36th language!
-/

namespace ToxRules.Senegal

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem sn_routing_1515_and_cap_dakar_invariants :
    directorySN.medicalEmergencyNumber = "1515" ∧
    "1515" ∈ allowedNumberDigits (some directorySN) ∧
    "338257018" ∈ allowedNumberDigits (some directorySN) ∧
    "221338257018" ∈ allowedNumberDigits (some directorySN) := by
  decide

/-! ## Wolof (`wo`) Clause-Bounded Negation Safety (`tey` / `ba tey` = "still") -/

def wolofNegators : List String :=
  [ "deedet", "du", "dul", "amul", "mukk", "budul" ]

def checkWolofNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ wolofNegators then some token else none
  else none

def wolofNegatorInClause (prefixTokens : List String) : Option String :=
  match checkWolofNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkWolofNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkWolofNegatorAt prefixTokens 3

/-- Safety theorem (36th language): Wolof `"ba tey"` ("still") NEVER negates a red flag. -/
theorem wolof_ba_tey_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ wolofNegators) :
    wolofNegatorInClause (xs ++ ["ba", "tey"]) = none := by
  have h1 : checkWolofNegatorAt (xs ++ ["ba", "tey"]) 1 = none := by
    unfold checkWolofNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ba", "tey"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ba", "tey"])[(xs ++ ["ba", "tey"]).length - 1] = "tey" := by
      simp [List.getElem_append_right]
    have hnv : "tey" ∉ wolofNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have h2 : checkWolofNegatorAt (xs ++ ["ba", "tey"]) 2 = none := by
    unfold checkWolofNegatorAt
    have hlen : 2 ≥ 1 ∧ 2 ≤ (xs ++ ["ba", "tey"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ba", "tey"])[(xs ++ ["ba", "tey"]).length - 2] = "ba" := by
      simp [List.getElem_append_right]
    have hnv : "ba" ∉ wolofNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have h3 : checkWolofNegatorAt (xs ++ ["ba", "tey"]) 3 = none := by
    unfold checkWolofNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ba", "tey"]).length - 3 < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ba", "tey"])[(xs ++ ["ba", "tey"]).length - 3] =
                  xs[(xs ++ ["ba", "tey"]).length - 3] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ba", "tey"]).length - 3] ∉ wolofNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [wolofNegatorInClause, h1, h2, h3]

theorem wolof_negation_examples :
    wolofNegatorInClause ["mungi", "ba", "tey"] = none ∧
    wolofNegatorInClause ["du", "am"] = some "du" := by
  decide

end ToxRules.Senegal
