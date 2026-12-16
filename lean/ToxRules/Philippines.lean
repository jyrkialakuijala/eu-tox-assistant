import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Japan

/-!
# Philippine Clinical Emergency Toxicology Rules (`PH` — `911` / UP-PGH NPMCC)

Formalizes clinical emergency toxicology rules for the Philippines (`911`, UP-PGH National
Poison Management and Control Center `+63 2 8524-1078`), *Naja philippinensis* neurotoxic cobra
& pufferfish tetrodotoxin invariants, and **Tagalog / Filipino (`tl`) Clause-Bounded Negation
Safety (`pa` = "still")** — 78th language!
-/

namespace ToxRules.Philippines

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore
open ToxRules.Japan

theorem ph_routing_911_and_up_pgh_invariants :
    directoryPH.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryPH) ∧
    "0285241078" ∈ allowedNumberDigits (some directoryPH) ∧
    "63285241078" ∈ allowedNumberDigits (some directoryPH) ∧
    triageFuguTtx.immediateAirwayVentilationPrep = true := by
  decide

/-! ## Tagalog / Filipino (`tl`) Clause-Bounded Negation Safety (`pa` = "still") -/

def tagalogNegators : List String :=
  [ "hindi", "wala", "huwag", "di", "walang", "ayaw" ]

def checkTagalogNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ tagalogNegators then some token else none
  else none

def tagalogNegatorInClause (prefixTokens : List String) : Option String :=
  match checkTagalogNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkTagalogNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkTagalogNegatorAt prefixTokens 3

/-- Safety theorem (78th language): Affirmative Tagalog `"pa"` ("still") NEVER negates. -/
theorem tagalog_pa_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ tagalogNegators) :
    tagalogNegatorInClause (xs ++ ["pa"]) = none := by
  have h1 : checkTagalogNegatorAt (xs ++ ["pa"]) 1 = none := by
    unfold checkTagalogNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["pa"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["pa"])[(xs ++ ["pa"]).length - 1] = "pa" := by
      simp [List.getElem_append_right]
    have hnv : "pa" ∉ tagalogNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkTagalogNegatorAt (xs ++ ["pa"]) d = none := by
    intro d hd
    unfold checkTagalogNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["pa"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["pa"])[(xs ++ ["pa"]).length - d] =
                  xs[(xs ++ ["pa"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["pa"]).length - d] ∉ tagalogNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [tagalogNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem tagalog_negation_examples :
    tagalogNegatorInClause ["bata", "pa"] = none ∧
    tagalogNegatorInClause ["bata", "hindi"] = some "hindi" := by
  decide

end ToxRules.Philippines
