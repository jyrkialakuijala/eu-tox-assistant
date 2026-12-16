import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Indonesia

/-!
# Lao Clinical Emergency Toxicology Rules (`LA` — Ambulance `1195`)

Formalizes clinical emergency routing for Laos (`1195`), methanol adulterated-alcohol invariants,
and **Lao (`lo`) Clause-Bounded Negation Safety (`nyang` = *ຍັງ* "still")** — 80th language!
-/

namespace ToxRules.Laos

open ToxRules.Routing
open ToxRules.Indonesia

theorem la_routing_1195_and_methanol_invariants :
    directoryLA.medicalEmergencyNumber = "1195" ∧
    "1195" ∈ allowedNumberDigits (some directoryLA) ∧
    triageOplosanMethanol.adhBlockadeAndDialysisEval = true := by
  decide

/-! ## Lao (`lo`) Clause-Bounded Negation Safety (`nyang` = *ຍັງ* "still") -/

def laoNegators : List String :=
  [ "bo", "bomi", "bomen", "ya", "pratsachak" ]

def checkLaoNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ laoNegators then some token else none
  else none

def laoNegatorInClause (prefixTokens : List String) : Option String :=
  match checkLaoNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkLaoNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkLaoNegatorAt prefixTokens 3

/-- Safety theorem (80th language): Affirmative Lao `"nyang"` (*ຍັງ* = "still") NEVER negates. -/
theorem lao_nyang_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ laoNegators) :
    laoNegatorInClause (xs ++ ["nyang"]) = none := by
  have h1 : checkLaoNegatorAt (xs ++ ["nyang"]) 1 = none := by
    unfold checkLaoNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["nyang"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["nyang"])[(xs ++ ["nyang"]).length - 1] = "nyang" := by
      simp [List.getElem_append_right]
    have hnv : "nyang" ∉ laoNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkLaoNegatorAt (xs ++ ["nyang"]) d = none := by
    intro d hd
    unfold checkLaoNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["nyang"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["nyang"])[(xs ++ ["nyang"]).length - d] =
                  xs[(xs ++ ["nyang"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["nyang"]).length - d] ∉ laoNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [laoNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem lao_negation_examples :
    laoNegatorInClause ["dek", "nyang"] = none ∧
    laoNegatorInClause ["dek", "bo"] = some "bo" := by
  decide

end ToxRules.Laos
