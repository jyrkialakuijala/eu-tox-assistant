import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Vietnamese Clinical Emergency Toxicology Rules (`VN` — `115` / Bach Mai PCC Hanoi)

Formalizes clinical emergency toxicology rules for Vietnam (Ambulance `115`, Bach Mai Hospital
Poison Control Center Hanoi 24/7 `+84 243 869 7501`), adulterated methanol / *Bungarus* krait
neurotoxic invariants, and **Vietnamese (`vi`) Clause-Bounded Negation Safety (`van` = *vẫn*
"still")** — 77th language!
-/

namespace ToxRules.Vietnam

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem vn_routing_115_and_bach_mai_invariants :
    directoryVN.medicalEmergencyNumber = "115" ∧
    "115" ∈ allowedNumberDigits (some directoryVN) ∧
    "02438697501" ∈ allowedNumberDigits (some directoryVN) ∧
    "842438697501" ∈ allowedNumberDigits (some directoryVN) ∧
    (triageAmeSnakebite
      { syndrome := .neurotoxic
        wbct20Clotted := none
        descendingCranialPalsy := true
        severeLocalOrSystemic := true }).prepareEarlyAirwaySupport = true := by
  decide

/-! ## Vietnamese (`vi`) Clause-Bounded Negation Safety (`van` = *vẫn* "still") -/

def vietnameseNegators : List String :=
  [ "khong", "chua", "chang", "dung", "cho", "khong-co" ]

def checkVietnameseNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ vietnameseNegators then some token else none
  else none

def vietnameseNegatorInClause (prefixTokens : List String) : Option String :=
  match checkVietnameseNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkVietnameseNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkVietnameseNegatorAt prefixTokens 3

/-- Safety theorem (77th language): Affirmative Vietnamese `"van"` (*vẫn* = "still") NEVER negates. -/
theorem vietnamese_van_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ vietnameseNegators) :
    vietnameseNegatorInClause (xs ++ ["van"]) = none := by
  have h1 : checkVietnameseNegatorAt (xs ++ ["van"]) 1 = none := by
    unfold checkVietnameseNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["van"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["van"])[(xs ++ ["van"]).length - 1] = "van" := by
      simp [List.getElem_append_right]
    have hnv : "van" ∉ vietnameseNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkVietnameseNegatorAt (xs ++ ["van"]) d = none := by
    intro d hd
    unfold checkVietnameseNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["van"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["van"])[(xs ++ ["van"]).length - d] =
                  xs[(xs ++ ["van"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["van"]).length - d] ∉ vietnameseNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [vietnameseNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem vietnamese_negation_examples :
    vietnameseNegatorInClause ["be", "van"] = none ∧
    vietnameseNegatorInClause ["be", "khong"] = some "khong" := by
  decide

end ToxRules.Vietnam
