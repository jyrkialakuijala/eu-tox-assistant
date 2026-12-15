import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Iranian Clinical Emergency Toxicology Rules (`IR` — EMS `115` / DPIC `190` & `1490`)

Formalizes clinical emergency toxicology rules for Iran (EMS `115`, National DPIC `190` / `1490`):
1. Aluminium phosphide (*"ghors-e berenj"* / rice tablet) strict NO-WATER rule & rescuer PPE,
   plus illicit methanol outbreak & organophosphate invariants.
2. **Persian / Farsi (`fa`) Clause-Bounded Negation Safety (`hanuz` = *هنوز* "still")** — 35th language!
-/

namespace ToxRules.Iran

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ir_routing_115_dpic_and_rice_tablet_invariants :
    directoryIR.medicalEmergencyNumber = "115" ∧
    "115" ∈ allowedNumberDigits (some directoryIR) ∧
    "190" ∈ allowedNumberDigits (some directoryIR) ∧
    "1490" ∈ allowedNumberDigits (some directoryIR) ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false := by
  decide

/-! ## Persian / Farsi (`fa`) Clause-Bounded Negation Safety (`hanuz` = *هنوز* "still") -/

def persianNegators : List String :=
  [ "na", "nist", "hich", "hargez", "bedune", "nah" ]

def checkPersianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ persianNegators then some token else none
  else none

def persianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkPersianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkPersianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkPersianNegatorAt prefixTokens 3

/-- Safety theorem (35th language): Persian/Farsi `"hanuz"` (*هنوز* = "still") NEVER negates. -/
theorem persian_hanuz_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ persianNegators) :
    persianNegatorInClause (xs ++ ["hanuz"]) = none := by
  have h1 : checkPersianNegatorAt (xs ++ ["hanuz"]) 1 = none := by
    unfold checkPersianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["hanuz"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["hanuz"])[(xs ++ ["hanuz"]).length - 1] = "hanuz" := by
      simp [List.getElem_append_right]
    have hnv : "hanuz" ∉ persianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkPersianNegatorAt (xs ++ ["hanuz"]) d = none := by
    intro d hd
    unfold checkPersianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["hanuz"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["hanuz"])[(xs ++ ["hanuz"]).length - d] = xs[(xs ++ ["hanuz"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["hanuz"]).length - d] ∉ persianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [persianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem persian_negation_examples :
    persianNegatorInClause ["u", "hanuz"] = none ∧
    persianNegatorInClause ["u", "bihush", "nist"] = some "nist" := by
  decide

end ToxRules.Iran
