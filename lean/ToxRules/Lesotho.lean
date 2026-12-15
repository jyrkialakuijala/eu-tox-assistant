import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Basotho Clinical Emergency Toxicology Rules (`LS` — Ambulance `122` / `112`)

Formalizes clinical emergency routing for Lesotho (Ambulance `122` / `112`; Police is `123`,
contrasted with Egypt's `123` Ambulance) and **Sesotho (`st`) Clause-Bounded Negation Safety
(`ntse` = *o ntse* "still")** — 55th language!
-/

namespace ToxRules.Lesotho

open ToxRules.Routing

theorem ls_routing_122_invariants :
    directoryLS.medicalEmergencyNumber = "122" ∧
    "122" ∈ allowedNumberDigits (some directoryLS) ∧
    "123" ∉ directoryLS.emergencyNumbers := by
  decide

/-! ## Sesotho (`st`) Clause-Bounded Negation Safety (`ntse` = "still") -/

def sesothoNegators : List String :=
  [ "che", "ha", "hase", "eseng", "ntle" ]

def checkSesothoNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ sesothoNegators then some token else none
  else none

def sesothoNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSesothoNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSesothoNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSesothoNegatorAt prefixTokens 3

/-- Safety theorem (55th language): Sesotho `"ntse"` (*o ntse* = "still") NEVER negates a red flag. -/
theorem sesotho_ntse_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ sesothoNegators) :
    sesothoNegatorInClause (xs ++ ["ntse"]) = none := by
  have h1 : checkSesothoNegatorAt (xs ++ ["ntse"]) 1 = none := by
    unfold checkSesothoNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ntse"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ntse"])[(xs ++ ["ntse"]).length - 1] = "ntse" := by
      simp [List.getElem_append_right]
    have hnv : "ntse" ∉ sesothoNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSesothoNegatorAt (xs ++ ["ntse"]) d = none := by
    intro d hd
    unfold checkSesothoNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ntse"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ntse"])[(xs ++ ["ntse"]).length - d] =
                  xs[(xs ++ ["ntse"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ntse"]).length - d] ∉ sesothoNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [sesothoNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem sesotho_negation_examples :
    sesothoNegatorInClause ["ngwana", "o", "ntse"] = none ∧
    sesothoNegatorInClause ["ngwana", "ha"] = some "ha" := by
  decide

end ToxRules.Lesotho
