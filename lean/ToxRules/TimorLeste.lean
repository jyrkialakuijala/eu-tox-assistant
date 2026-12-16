import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Timorese Clinical Emergency Toxicology Rules (`TL` — Ambulance `110` / `112`)

Formalizes clinical emergency routing for Timor-Leste (`110` / `112`), Russell's viper /
paraffin invariants, and **Tetum (`tet`) Clause-Bounded Negation Safety (`sei` = "still")** —
81st language!
-/

namespace ToxRules.TimorLeste

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem tl_routing_110_and_clinical_invariants :
    directoryTL.medicalEmergencyNumber = "110" ∧
    "110" ∈ allowedNumberDigits (some directoryTL) ∧
    "112" ∈ allowedNumberDigits (some directoryTL) ∧
    (triageParaffinKerosene true).allowEmesis = false := by
  decide

/-! ## Tetum (`tet`) Clause-Bounded Negation Safety (`sei` = "still") -/

def tetumNegators : List String :=
  [ "lae", "la", "labele", "laos", "dauk", "keta" ]

def checkTetumNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ tetumNegators then some token else none
  else none

def tetumNegatorInClause (prefixTokens : List String) : Option String :=
  match checkTetumNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkTetumNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkTetumNegatorAt prefixTokens 3

/-- Safety theorem (81st language): Affirmative Tetum `"sei"` ("still") NEVER negates. -/
theorem tetum_sei_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ tetumNegators) :
    tetumNegatorInClause (xs ++ ["sei"]) = none := by
  have h1 : checkTetumNegatorAt (xs ++ ["sei"]) 1 = none := by
    unfold checkTetumNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["sei"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["sei"])[(xs ++ ["sei"]).length - 1] = "sei" := by
      simp [List.getElem_append_right]
    have hnv : "sei" ∉ tetumNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkTetumNegatorAt (xs ++ ["sei"]) d = none := by
    intro d hd
    unfold checkTetumNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["sei"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["sei"])[(xs ++ ["sei"]).length - d] =
                  xs[(xs ++ ["sei"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["sei"]).length - d] ∉ tetumNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [tetumNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem tetum_negation_examples :
    tetumNegatorInClause ["nia", "sei"] = none ∧
    tetumNegatorInClause ["nia", "la"] = some "la" := by
  decide

end ToxRules.TimorLeste
