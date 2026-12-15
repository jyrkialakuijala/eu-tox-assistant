import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Somali Clinical Emergency Toxicology Rules (`SO` — Ambulance `999` / Red Crescent `446`)

Formalizes clinical emergency routing for Somalia (Aamin Ambulance `999`, Somali Red Crescent
`446`) and **Somali (`so`) Clause-Bounded Negation Safety (`weli` = "still")** — 52nd language!
-/

namespace ToxRules.Somalia

open ToxRules.Routing

theorem so_routing_999_invariants :
    directorySO.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directorySO) ∧
    "446" ∈ allowedNumberDigits (some directorySO) := by
  decide

/-! ## Somali (`so`) Clause-Bounded Negation Safety (`weli` = "still") -/

def somaliNegators : List String :=
  [ "maya", "ma", "aan", "la'aan", "marnaba", "waxba" ]

def checkSomaliNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ somaliNegators then some token else none
  else none

def somaliNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSomaliNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSomaliNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSomaliNegatorAt prefixTokens 3

/-- Safety theorem (52nd language): Somali `"weli"` ("still") NEVER negates a red flag. -/
theorem somali_weli_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ somaliNegators) :
    somaliNegatorInClause (xs ++ ["weli"]) = none := by
  have h1 : checkSomaliNegatorAt (xs ++ ["weli"]) 1 = none := by
    unfold checkSomaliNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["weli"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["weli"])[(xs ++ ["weli"]).length - 1] = "weli" := by
      simp [List.getElem_append_right]
    have hnv : "weli" ∉ somaliNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSomaliNegatorAt (xs ++ ["weli"]) d = none := by
    intro d hd
    unfold checkSomaliNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["weli"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["weli"])[(xs ++ ["weli"]).length - d] =
                  xs[(xs ++ ["weli"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["weli"]).length - d] ∉ somaliNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [somaliNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem somali_negation_examples :
    somaliNegatorInClause ["ilmaha", "weli"] = none ∧
    somaliNegatorInClause ["ilmaha", "ma"] = some "ma" := by
  decide

end ToxRules.Somalia
