import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Faroese Clinical Emergency Toxicology Rules (`FO` — `112` / `1870` / Danish Giftlinjen)

Formalizes clinical emergency routing for the Faroe Islands (`112`, after-hours medical `1870`,
cross-border 24/7 poison consultation via Danish Giftlinjen `+45 82 12 12 12`) and
**Faroese (`fo`) Clause-Bounded Negation Safety (`enn` = "still")** — 58th language!
-/

namespace ToxRules.FaroeIslands

open ToxRules.Routing

theorem fo_routing_and_giftlinjen_invariants :
    directoryFO.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryFO) ∧
    "1870" ∈ allowedNumberDigits (some directoryFO) ∧
    "4582121212" ∈ allowedNumberDigits (some directoryFO) := by
  decide

/-! ## Faroese (`fo`) Clause-Bounded Negation Safety (`enn` = "still") -/

def faroeseNegators : List String :=
  [ "nei", "ikki", "aldri", "eingin", "uttan", "hvørki" ]

def checkFaroeseNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ faroeseNegators then some token else none
  else none

def faroeseNegatorInClause (prefixTokens : List String) : Option String :=
  match checkFaroeseNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkFaroeseNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkFaroeseNegatorAt prefixTokens 3

/-- Safety theorem (58th language): Faroese `"enn"` ("still") NEVER negates a red flag. -/
theorem faroese_enn_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ faroeseNegators) :
    faroeseNegatorInClause (xs ++ ["enn"]) = none := by
  have h1 : checkFaroeseNegatorAt (xs ++ ["enn"]) 1 = none := by
    unfold checkFaroeseNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["enn"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["enn"])[(xs ++ ["enn"]).length - 1] = "enn" := by
      simp [List.getElem_append_right]
    have hnv : "enn" ∉ faroeseNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkFaroeseNegatorAt (xs ++ ["enn"]) d = none := by
    intro d hd
    unfold checkFaroeseNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["enn"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["enn"])[(xs ++ ["enn"]).length - d] =
                  xs[(xs ++ ["enn"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["enn"]).length - d] ∉ faroeseNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [faroeseNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem faroese_negation_examples :
    faroeseNegatorInClause ["barnið", "er", "enn"] = none ∧
    faroeseNegatorInClause ["barnið", "er", "ikki"] = some "ikki" := by
  decide

end ToxRules.FaroeIslands
