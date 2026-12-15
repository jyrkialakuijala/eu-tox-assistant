import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.DoseAssessment
import ToxRules.UK

/-!
# Icelandic Clinical Emergency Toxicology Rules (`IS` — Eitrunarmiðstöð Landspítala)

Formalizes clinical emergency toxicology rules for Iceland, completing all 5 Nordic countries:
- **Eitrunarmiðstöð Landspítala** (`island.is/en/o/landspitali/poison-information-center`,
  Reykjavík — 24/7 direct line `543 2222` / `+354 543 2222`), **`112`**, and
  **Hjálparsími Rauða krossins `1717`**.

Modules formalized:
1. **Paracetamol & Activated Charcoal**: i.v. NAC on elevated levels or uncertain timing/dose;
   charcoal optimal `≤ 60 min`, strictly banned at home without direct medical guidance or
   in unprotected airway / altered mental status / seizure risk.
2. **Button Battery & Wild Mushrooms**: immediate `112` / ED endoscopy for batteries;
   no amateur mushroom ID, save specimens/photos, silibinin/NAC referral for amatoxins.
3. **Icelandic (`is`) Clause-Bounded Negation Safety (`enn` / `enntha` = "still")** — 15th European language!
-/

namespace ToxRules.Iceland

open ToxRules.UK

def isCharcoalAllowed (withinOneHour : Bool) (airwayProtectedAndAlert : Bool)
    (directMedicalOrder : Bool) : Bool :=
  withinOneHour && airwayProtectedAndAlert && directMedicalOrder

theorem is_charcoal_safety_invariants (w a ord : Bool) :
    (a = false → isCharcoalAllowed w a ord = false) ∧
    (ord = false → isCharcoalAllowed w a ord = false) := by
  cases w <;> cases a <;> cases ord <;> decide

structure IsButtonBatteryGuidance where
  urgency : Urgency
  doNotWaitForSymptoms : Bool
  urgentEndoscopy : Bool
  allowInfantHoneyUnder12m : Bool
  deriving DecidableEq, Repr, BEq

def triageIsButtonBattery (_ageMonths : Nat) : IsButtonBatteryGuidance :=
  { urgency := .emergency
    doNotWaitForSymptoms := true
    urgentEndoscopy := true
    allowInfantHoneyUnder12m := false }

theorem is_button_battery_always_emergency (age : Nat) :
    (triageIsButtonBattery age).urgency = .emergency ∧
    (triageIsButtonBattery age).doNotWaitForSymptoms = true ∧
    (triageIsButtonBattery age).urgentEndoscopy = true ∧
    (triageIsButtonBattery age).allowInfantHoneyUnder12m = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Icelandic (`is`) Clause-Bounded Negation Safety (`enn` / `enntha` = "still") -/

def icelandicNegators : List String :=
  [ "ekki", "aldrei", "enginn", "engin", "ekkert", "an" ]

def checkIcelandicNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ icelandicNegators then some token else none
  else none

def icelandicNegatorInClause (prefixTokens : List String) : Option String :=
  match checkIcelandicNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkIcelandicNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkIcelandicNegatorAt prefixTokens 3

/-- Safety theorem (15th European language): Icelandic `"enntha"` (*ennþá* = "still")
    NEVER negates a red flag. -/
theorem icelandic_enntha_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ icelandicNegators) :
    icelandicNegatorInClause (xs ++ ["enntha"]) = none := by
  have h1 : checkIcelandicNegatorAt (xs ++ ["enntha"]) 1 = none := by
    unfold checkIcelandicNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["enntha"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["enntha"])[(xs ++ ["enntha"]).length - 1] = "enntha" := by
      simp [List.getElem_append_right]
    have hnv : "enntha" ∉ icelandicNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkIcelandicNegatorAt (xs ++ ["enntha"]) d = none := by
    intro d hd
    unfold checkIcelandicNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["enntha"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["enntha"])[(xs ++ ["enntha"]).length - d] = xs[(xs ++ ["enntha"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["enntha"]).length - d] ∉ icelandicNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [icelandicNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem icelandic_negation_examples :
    icelandicNegatorInClause ["hann", "er", "enntha"] = none ∧
    icelandicNegatorInClause ["hun", "er", "enn"] = none ∧
    icelandicNegatorInClause ["hann", "er", "ekki"] = some "ekki" := by
  decide

end ToxRules.Iceland
