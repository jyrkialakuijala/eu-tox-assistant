import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Bangladeshi Clinical Emergency Toxicology Rules (`BD` — `999` / Shastho Batayon `16263`)

Formalizes clinical emergency toxicology routing for Bangladesh (`999` / `16263`), WHO SEARO
snakebite & organophosphate/paraquat invariants, and **Bengali (`bn`) Clause-Bounded Negation
Safety (`ekhono` = *এখনো* "still")** — 73rd language!
-/

namespace ToxRules.Bangladesh

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem bd_routing_999_and_clinical_invariants :
    directoryBD.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryBD) ∧
    "16263" ∈ allowedNumberDigits (some directoryBD) ∧
    (triageParaquat 95).allowSupplementalOxygen = false := by
  decide

/-! ## Bengali (`bn`) Clause-Bounded Negation Safety (`ekhono` = *এখনো* "still") -/

def bengaliNegators : List String :=
  [ "na", "noi", "nei", "ni", "noy", "chhara" ]

def checkBengaliNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ bengaliNegators then some token else none
  else none

def bengaliNegatorInClause (prefixTokens : List String) : Option String :=
  match checkBengaliNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkBengaliNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkBengaliNegatorAt prefixTokens 3

/-- Safety theorem (73rd language): Affirmative Bengali `"ekhono"` (*এখনো* = "still") NEVER negates. -/
theorem bengali_ekhono_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ bengaliNegators) :
    bengaliNegatorInClause (xs ++ ["ekhono"]) = none := by
  have h1 : checkBengaliNegatorAt (xs ++ ["ekhono"]) 1 = none := by
    unfold checkBengaliNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ekhono"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ekhono"])[(xs ++ ["ekhono"]).length - 1] = "ekhono" := by
      simp [List.getElem_append_right]
    have hnv : "ekhono" ∉ bengaliNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkBengaliNegatorAt (xs ++ ["ekhono"]) d = none := by
    intro d hd
    unfold checkBengaliNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ekhono"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ekhono"])[(xs ++ ["ekhono"]).length - d] =
                  xs[(xs ++ ["ekhono"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ekhono"]).length - d] ∉ bengaliNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [bengaliNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem bengali_negation_examples :
    bengaliNegatorInClause ["shishu", "ekhono"] = none ∧
    bengaliNegatorInClause ["shishu", "nei"] = some "nei" := by
  decide

end ToxRules.Bangladesh
