import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Botswanan Clinical Emergency Toxicology Rules (`BW` — Ambulance `997` / `911` / `112`)

Formalizes clinical emergency toxicology routing for Botswana (Toll-free Ambulance `997` /
Medical Rescue `911` / `112`), Southern African snakebite & paraffin invariants, and
**Setswana (`tn`) Clause-Bounded Negation Safety (`santse` = "still")** — 46th language!
-/

namespace ToxRules.Botswana

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem bw_routing_997_invariants :
    directoryBW.medicalEmergencyNumber = "997" ∧
    "997" ∈ allowedNumberDigits (some directoryBW) ∧
    "911" ∈ allowedNumberDigits (some directoryBW) ∧
    "112" ∈ allowedNumberDigits (some directoryBW) := by
  decide

/-! ## Setswana (`tn`) Clause-Bounded Negation Safety (`santse` = "still") -/

def setswanaNegators : List String :=
  [ "nyaa", "ga", "gase", "eseng", "kwantle" ]

def checkSetswanaNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ setswanaNegators then some token else none
  else none

def setswanaNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSetswanaNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSetswanaNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSetswanaNegatorAt prefixTokens 3

/-- Safety theorem (46th language): Setswana `"santse"` (*o santse* = "still") NEVER negates a red flag. -/
theorem setswana_santse_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ setswanaNegators) :
    setswanaNegatorInClause (xs ++ ["santse"]) = none := by
  have h1 : checkSetswanaNegatorAt (xs ++ ["santse"]) 1 = none := by
    unfold checkSetswanaNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["santse"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["santse"])[(xs ++ ["santse"]).length - 1] = "santse" := by
      simp [List.getElem_append_right]
    have hnv : "santse" ∉ setswanaNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSetswanaNegatorAt (xs ++ ["santse"]) d = none := by
    intro d hd
    unfold checkSetswanaNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["santse"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["santse"])[(xs ++ ["santse"]).length - d] =
                  xs[(xs ++ ["santse"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["santse"]).length - d] ∉ setswanaNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [setswanaNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem setswana_negation_examples :
    setswanaNegatorInClause ["ngwana", "o", "santse"] = none ∧
    setswanaNegatorInClause ["ngwana", "ga"] = some "ga" := by
  decide

end ToxRules.Botswana
