import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Pakistani Clinical Emergency Toxicology Rules (`PK` — WHO/EMRO: Rescue `1122` / Edhi `115`)

Formalizes clinical emergency routing for Pakistan (Rescue `1122` / Edhi Ambulance `115`,
explicitly excluding `15` Police — completing **100% of all 22 WHO Eastern Mediterranean Region
[WHO/EMRO] jurisdictions**), aluminium phosphide (*wheat pills* / *gandum ki goli*) strict
NO-WATER & paraquat oxygen-avoidance invariants, and **Urdu (`ur`) Clause-Bounded Negation
Safety (`abhi` = *ابھی* "still")** — **65th verified language**!
-/

namespace ToxRules.Pakistan

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem pk_routing_1122_and_alp_invariants :
    directoryPK.medicalEmergencyNumber = "1122" ∧
    "1122" ∈ allowedNumberDigits (some directoryPK) ∧
    "115" ∈ allowedNumberDigits (some directoryPK) ∧
    "15" ∉ allowedNumberDigits (some directoryPK) ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false ∧
    (triageParaquat 95).allowSupplementalOxygen = false := by
  decide

/-! ## Urdu (`ur`) Clause-Bounded Negation Safety (`abhi` = *ابھی* "still") -/

def urduNegators : List String :=
  [ "nahin", "nahi", "na", "mat", "baghair", "kabhi-nahin" ]

def checkUrduNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ urduNegators then some token else none
  else none

def urduNegatorInClause (prefixTokens : List String) : Option String :=
  match checkUrduNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkUrduNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkUrduNegatorAt prefixTokens 3

/-- Safety theorem (65th language): Affirmative Urdu `"abhi"` (*ابھی* = "still") NEVER negates. -/
theorem urdu_abhi_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ urduNegators) :
    urduNegatorInClause (xs ++ ["abhi"]) = none := by
  have h1 : checkUrduNegatorAt (xs ++ ["abhi"]) 1 = none := by
    unfold checkUrduNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["abhi"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["abhi"])[(xs ++ ["abhi"]).length - 1] = "abhi" := by
      simp [List.getElem_append_right]
    have hnv : "abhi" ∉ urduNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkUrduNegatorAt (xs ++ ["abhi"]) d = none := by
    intro d hd
    unfold checkUrduNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["abhi"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["abhi"])[(xs ++ ["abhi"]).length - d] =
                  xs[(xs ++ ["abhi"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["abhi"]).length - d] ∉ urduNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [urduNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem urdu_negation_examples :
    urduNegatorInClause ["bacha", "abhi"] = none ∧
    urduNegatorInClause ["bacha", "nahin"] = some "nahin" := by
  decide

end ToxRules.Pakistan
