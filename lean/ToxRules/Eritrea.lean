import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Eritrean Clinical Emergency Toxicology Rules (`ER` — Ambulance `114`)

Formalizes clinical emergency routing for Eritrea (Ambulance `114`; Police `113`, Fire `116`)
and **Tigrinya (`ti`) Clause-Bounded Negation Safety (`gena` = *ገና* "still")** — 53rd language!
-/

namespace ToxRules.Eritrea

open ToxRules.Routing

theorem er_routing_114_invariants :
    directoryER.medicalEmergencyNumber = "114" ∧
    "114" ∈ allowedNumberDigits (some directoryER) := by
  decide

/-! ## Tigrinya (`ti`) Clause-Bounded Negation Safety (`gena` = *ገና* "still") -/

def tigrinyaNegators : List String :=
  [ "ayfal", "aykonen", "yelen", "bizey", "qetsi" ]

def checkTigrinyaNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ tigrinyaNegators then some token else none
  else none

def tigrinyaNegatorInClause (prefixTokens : List String) : Option String :=
  match checkTigrinyaNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkTigrinyaNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkTigrinyaNegatorAt prefixTokens 3

/-- Safety theorem (53rd language): Affirmative standalone Tigrinya `"gena"` (*ገና* = "still")
    NEVER negates a red flag. -/
theorem tigrinya_gena_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ tigrinyaNegators) :
    tigrinyaNegatorInClause (xs ++ ["gena"]) = none := by
  have h1 : checkTigrinyaNegatorAt (xs ++ ["gena"]) 1 = none := by
    unfold checkTigrinyaNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["gena"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["gena"])[(xs ++ ["gena"]).length - 1] = "gena" := by
      simp [List.getElem_append_right]
    have hnv : "gena" ∉ tigrinyaNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkTigrinyaNegatorAt (xs ++ ["gena"]) d = none := by
    intro d hd
    unfold checkTigrinyaNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["gena"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["gena"])[(xs ++ ["gena"]).length - d] =
                  xs[(xs ++ ["gena"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["gena"]).length - d] ∉ tigrinyaNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [tigrinyaNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem tigrinya_negation_examples :
    tigrinyaNegatorInClause ["qol'a", "gena"] = none ∧
    tigrinyaNegatorInClause ["qol'a", "yelen"] = some "yelen" := by
  decide

end ToxRules.Eritrea
