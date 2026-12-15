import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Andorran Clinical Emergency Toxicology Rules (`AD` — SUM `116` / `112`)

Formalizes clinical emergency routing for Andorra (SUM *Servei d'Urgències Mèdiques* `116` /
`112` / `118`) and **Catalan (`ca`) Clause-Bounded Negation Safety (`encara` = "still")** —
47th language!
-/

namespace ToxRules.Andorra

open ToxRules.Routing

theorem ad_routing_116_invariants :
    directoryAD.medicalEmergencyNumber = "116" ∧
    "116" ∈ allowedNumberDigits (some directoryAD) ∧
    "112" ∈ allowedNumberDigits (some directoryAD) := by
  decide

/-! ## Catalan (`ca`) Clause-Bounded Negation Safety (`encara` = "still") -/

def catalanNegators : List String :=
  [ "no", "mai", "gens", "sense", "tampoc", "ni" ]

def checkCatalanNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ catalanNegators then some token else none
  else none

def catalanNegatorInClause (prefixTokens : List String) : Option String :=
  match checkCatalanNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkCatalanNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkCatalanNegatorAt prefixTokens 3

/-- Safety theorem (47th language): Catalan `"encara"` ("still") NEVER negates a red flag. -/
theorem catalan_encara_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ catalanNegators) :
    catalanNegatorInClause (xs ++ ["encara"]) = none := by
  have h1 : checkCatalanNegatorAt (xs ++ ["encara"]) 1 = none := by
    unfold checkCatalanNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["encara"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["encara"])[(xs ++ ["encara"]).length - 1] = "encara" := by
      simp [List.getElem_append_right]
    have hnv : "encara" ∉ catalanNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkCatalanNegatorAt (xs ++ ["encara"]) d = none := by
    intro d hd
    unfold checkCatalanNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["encara"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["encara"])[(xs ++ ["encara"]).length - d] =
                  xs[(xs ++ ["encara"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["encara"]).length - d] ∉ catalanNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [catalanNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem catalan_negation_examples :
    catalanNegatorInClause ["el", "nen", "encara"] = none ∧
    catalanNegatorInClause ["el", "nen", "no"] = some "no" := by
  decide

end ToxRules.Andorra
