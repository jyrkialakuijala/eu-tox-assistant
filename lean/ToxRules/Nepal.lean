import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Nepali Clinical Emergency Toxicology Rules (`NP` — Ambulance `102` / `112`)

Formalizes clinical emergency toxicology routing for Nepal (`102` / `112`), Terai krait/cobra
neurotoxic snakebite & aluminium phosphide NO-WATER invariants, and **Nepali (`ne`)
Clause-Bounded Negation Safety (`ajhai` = *अझै* "still")** — 74th language!
-/

namespace ToxRules.Nepal

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem np_routing_102_and_clinical_invariants :
    directoryNP.medicalEmergencyNumber = "102" ∧
    "102" ∈ allowedNumberDigits (some directoryNP) ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false ∧
    (triageAmeSnakebite
      { syndrome := .neurotoxic
        wbct20Clotted := none
        descendingCranialPalsy := true
        severeLocalOrSystemic := true }).prepareEarlyAirwaySupport = true := by
  decide

/-! ## Nepali (`ne`) Clause-Bounded Negation Safety (`ajhai` = *अझै* "still") -/

def nepaliNegators : List String :=
  [ "hoina", "chhaina", "chaina", "na", "bina", "kahi-hoina" ]

def checkNepaliNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ nepaliNegators then some token else none
  else none

def nepaliNegatorInClause (prefixTokens : List String) : Option String :=
  match checkNepaliNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkNepaliNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkNepaliNegatorAt prefixTokens 3

/-- Safety theorem (74th language): Affirmative Nepali `"ajhai"` (*अझै* = "still") NEVER negates. -/
theorem nepali_ajhai_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ nepaliNegators) :
    nepaliNegatorInClause (xs ++ ["ajhai"]) = none := by
  have h1 : checkNepaliNegatorAt (xs ++ ["ajhai"]) 1 = none := by
    unfold checkNepaliNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ajhai"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ajhai"])[(xs ++ ["ajhai"]).length - 1] = "ajhai" := by
      simp [List.getElem_append_right]
    have hnv : "ajhai" ∉ nepaliNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkNepaliNegatorAt (xs ++ ["ajhai"]) d = none := by
    intro d hd
    unfold checkNepaliNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ajhai"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ajhai"])[(xs ++ ["ajhai"]).length - d] =
                  xs[(xs ++ ["ajhai"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ajhai"]).length - d] ∉ nepaliNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [nepaliNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem nepali_negation_examples :
    nepaliNegatorInClause ["bachcha", "ajhai"] = none ∧
    nepaliNegatorInClause ["bachcha", "chhaina"] = some "chhaina" := by
  decide

end ToxRules.Nepal
