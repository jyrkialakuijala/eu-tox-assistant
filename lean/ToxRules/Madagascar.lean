import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Malagasy Clinical Emergency Toxicology Rules (`MG` — Ambulance `118` / `112`)

Formalizes clinical emergency routing for Madagascar (Ambulance `118` / Mobile `112`) and
**Malagasy (`mg`) Clause-Bounded Negation Safety (`mbola` = "still")** — 49th language!
-/

namespace ToxRules.Madagascar

open ToxRules.Routing

theorem mg_routing_118_invariants :
    directoryMG.medicalEmergencyNumber = "118" ∧
    "118" ∈ allowedNumberDigits (some directoryMG) ∧
    "112" ∈ allowedNumberDigits (some directoryMG) := by
  decide

/-! ## Malagasy (`mg`) Clause-Bounded Negation Safety (`mbola` = "still") -/

def malagasyNegators : List String :=
  [ "tsia", "tsy", "tsisy", "velively", "afa-tsy" ]

def checkMalagasyNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ malagasyNegators then some token else none
  else none

def malagasyNegatorInClause (prefixTokens : List String) : Option String :=
  match checkMalagasyNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkMalagasyNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkMalagasyNegatorAt prefixTokens 3

/-- Safety theorem (49th language): Malagasy `"mbola"` ("still") NEVER negates a red flag. -/
theorem malagasy_mbola_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ malagasyNegators) :
    malagasyNegatorInClause (xs ++ ["mbola"]) = none := by
  have h1 : checkMalagasyNegatorAt (xs ++ ["mbola"]) 1 = none := by
    unfold checkMalagasyNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["mbola"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["mbola"])[(xs ++ ["mbola"]).length - 1] = "mbola" := by
      simp [List.getElem_append_right]
    have hnv : "mbola" ∉ malagasyNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkMalagasyNegatorAt (xs ++ ["mbola"]) d = none := by
    intro d hd
    unfold checkMalagasyNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["mbola"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["mbola"])[(xs ++ ["mbola"]).length - d] =
                  xs[(xs ++ ["mbola"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["mbola"]).length - d] ∉ malagasyNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [malagasyNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem malagasy_negation_examples :
    malagasyNegatorInClause ["ny", "zaza", "mbola"] = none ∧
    malagasyNegatorInClause ["ny", "zaza", "tsy"] = some "tsy" := by
  decide

end ToxRules.Madagascar
