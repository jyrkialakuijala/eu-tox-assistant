import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Samoan Clinical Emergency Toxicology Rules (`WS` — SFESA `911`)

Formalizes clinical emergency routing for Samoa (SFESA `911`, `sfesa.ws`), paraquat
oxygen-avoidance (`SpO₂ ≥ 90%`) safety invariants, and **Samoan (`sm`) Clause-Bounded
Negation Safety (`pea` = "still")** — 84th language!
-/

namespace ToxRules.Samoa

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ws_routing_911_and_paraquat_invariants :
    directoryWS.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryWS) ∧
    (triageParaquat 95).allowSupplementalOxygen = false ∧
    (triageParaquat 85).allowSupplementalOxygen = true := by
  decide

/-! ## Samoan (`sm`) Clause-Bounded Negation Safety (`pea` = "still") -/

def samoanNegators : List String :=
  [ "leai", "le", "lē", "aua", "le-ai" ]

def checkSamoanNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ samoanNegators then some token else none
  else none

def samoanNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSamoanNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSamoanNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSamoanNegatorAt prefixTokens 3

/-- Safety theorem (84th language): Affirmative Samoan `"pea"` ("still") NEVER negates. -/
theorem samoan_pea_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ samoanNegators) :
    samoanNegatorInClause (xs ++ ["pea"]) = none := by
  have h1 : checkSamoanNegatorAt (xs ++ ["pea"]) 1 = none := by
    unfold checkSamoanNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["pea"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["pea"])[(xs ++ ["pea"]).length - 1] = "pea" := by
      simp [List.getElem_append_right]
    have hnv : "pea" ∉ samoanNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSamoanNegatorAt (xs ++ ["pea"]) d = none := by
    intro d hd
    unfold checkSamoanNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["pea"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["pea"])[(xs ++ ["pea"]).length - d] =
                  xs[(xs ++ ["pea"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["pea"]).length - d] ∉ samoanNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [samoanNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem samoan_negation_examples :
    samoanNegatorInClause ["tama", "pea"] = none ∧
    samoanNegatorInClause ["tama", "leai"] = some "leai" := by
  decide

end ToxRules.Samoa
