import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Thai Clinical Emergency Toxicology Rules (`TH` — EMS `1669` / Ramathibodi `1367` 24/7)

Formalizes clinical emergency toxicology rules for Thailand (Nationwide EMS `1669`, Ramathibodi
Poison Center 24/7 `1367`), WHO SEARO snakebite (hemotoxic Malayan pit viper / Russell's viper
20WBCT vs. neurotoxic krait / cobra airway prep), and **Thai (`th`) Clause-Bounded Negation
Safety (`yang` = *ยัง* "still")** — 76th language!
-/

namespace ToxRules.Thailand

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem th_routing_1669_and_1367_invariants :
    directoryTH.medicalEmergencyNumber = "1669" ∧
    "1669" ∈ allowedNumberDigits (some directoryTH) ∧
    "1367" ∈ allowedNumberDigits (some directoryTH) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).systemicAntivenomIndicated = true := by
  decide

/-! ## Thai (`th`) Clause-Bounded Negation Safety (`yang` = *ยัง* "still") -/

def thaiNegators : List String :=
  [ "mai", "maichai", "maimi", "plao", "ya", "prajjak" ]

def checkThaiNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ thaiNegators then some token else none
  else none

def thaiNegatorInClause (prefixTokens : List String) : Option String :=
  match checkThaiNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkThaiNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkThaiNegatorAt prefixTokens 3

/-- Safety theorem (76th language): Affirmative Thai `"yang"` (*ยัง* = "still") NEVER negates. -/
theorem thai_yang_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ thaiNegators) :
    thaiNegatorInClause (xs ++ ["yang"]) = none := by
  have h1 : checkThaiNegatorAt (xs ++ ["yang"]) 1 = none := by
    unfold checkThaiNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["yang"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["yang"])[(xs ++ ["yang"]).length - 1] = "yang" := by
      simp [List.getElem_append_right]
    have hnv : "yang" ∉ thaiNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkThaiNegatorAt (xs ++ ["yang"]) d = none := by
    intro d hd
    unfold checkThaiNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["yang"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["yang"])[(xs ++ ["yang"]).length - d] =
                  xs[(xs ++ ["yang"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["yang"]).length - d] ∉ thaiNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [thaiNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem thai_negation_examples :
    thaiNegatorInClause ["dek", "yang"] = none ∧
    thaiNegatorInClause ["dek", "mai"] = some "mai" := by
  decide

end ToxRules.Thailand
