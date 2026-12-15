import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Malawian Clinical Emergency Toxicology Rules (`MW` — Ambulance `998` / `997`)

Formalizes clinical emergency routing for Malawi (Ambulance `998` / `997`) and
**Chichewa (`ny`) Clause-Bounded Negation Safety (`akali` = "still")** — 50th language!
-/

namespace ToxRules.Malawi

open ToxRules.Routing

theorem mw_routing_998_invariants :
    directoryMW.medicalEmergencyNumber = "998" ∧
    "998" ∈ allowedNumberDigits (some directoryMW) ∧
    "997" ∈ allowedNumberDigits (some directoryMW) := by
  decide

/-! ## Chichewa (`ny`) Clause-Bounded Negation Safety (`akali` = "still") -/

def chichewaNegators : List String :=
  [ "ayi", "palibe", "sali", "popanda", "osati" ]

def checkChichewaNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ chichewaNegators then some token else none
  else none

def chichewaNegatorInClause (prefixTokens : List String) : Option String :=
  match checkChichewaNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkChichewaNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkChichewaNegatorAt prefixTokens 3

/-- Safety theorem (50th language): Chichewa `"akali"` ("still") NEVER negates a red flag. -/
theorem chichewa_akali_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ chichewaNegators) :
    chichewaNegatorInClause (xs ++ ["akali"]) = none := by
  have h1 : checkChichewaNegatorAt (xs ++ ["akali"]) 1 = none := by
    unfold checkChichewaNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["akali"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["akali"])[(xs ++ ["akali"]).length - 1] = "akali" := by
      simp [List.getElem_append_right]
    have hnv : "akali" ∉ chichewaNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkChichewaNegatorAt (xs ++ ["akali"]) d = none := by
    intro d hd
    unfold checkChichewaNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["akali"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["akali"])[(xs ++ ["akali"]).length - d] =
                  xs[(xs ++ ["akali"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["akali"]).length - d] ∉ chichewaNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [chichewaNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem chichewa_negation_examples :
    chichewaNegatorInClause ["mwana", "akali"] = none ∧
    chichewaNegatorInClause ["mwana", "sali"] = some "sali" := by
  decide

end ToxRules.Malawi
