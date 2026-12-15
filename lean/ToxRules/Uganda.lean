import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Ugandan Clinical Emergency Toxicology Rules (`UG` — Emergency `999` / `112`)

Formalizes clinical emergency toxicology routing for Uganda (`999` / `112`, hospital ED fallback),
East African organophosphate/paraffin/snakebite invariants, and **Luganda (`lg`) Clause-Bounded
Negation Safety (`akyali` = "still")** — 44th language!
-/

namespace ToxRules.Uganda

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ug_routing_999_invariants :
    directoryUG.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryUG) ∧
    "112" ∈ allowedNumberDigits (some directoryUG) ∧
    directoryUG.ifNoPublicLine.isSome = true := by
  decide

/-! ## Luganda (`lg`) Clause-Bounded Negation Safety (`akyali` = "still") -/

def lugandaNegators : List String :=
  [ "nedda", "si", "te", "tali", "watali", "butaba" ]

def checkLugandaNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ lugandaNegators then some token else none
  else none

def lugandaNegatorInClause (prefixTokens : List String) : Option String :=
  match checkLugandaNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkLugandaNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkLugandaNegatorAt prefixTokens 3

/-- Safety theorem (44th language): Luganda `"akyali"` ("still") NEVER negates a red flag. -/
theorem luganda_akyali_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ lugandaNegators) :
    lugandaNegatorInClause (xs ++ ["akyali"]) = none := by
  have h1 : checkLugandaNegatorAt (xs ++ ["akyali"]) 1 = none := by
    unfold checkLugandaNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["akyali"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["akyali"])[(xs ++ ["akyali"]).length - 1] = "akyali" := by
      simp [List.getElem_append_right]
    have hnv : "akyali" ∉ lugandaNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkLugandaNegatorAt (xs ++ ["akyali"]) d = none := by
    intro d hd
    unfold checkLugandaNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["akyali"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["akyali"])[(xs ++ ["akyali"]).length - d] =
                  xs[(xs ++ ["akyali"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["akyali"]).length - d] ∉ lugandaNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [lugandaNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem luganda_negation_examples :
    lugandaNegatorInClause ["omwana", "akyali"] = none ∧
    lugandaNegatorInClause ["omwana", "tali"] = some "tali" := by
  decide

end ToxRules.Uganda
