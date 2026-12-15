import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.UK
import ToxRules.Belgium

/-!
# Luxembourgish Clinical Emergency Toxicology Rules (`LU` — public.lu / esante.lu / Centre Antipoisons)

Formalizes clinical emergency toxicology rules for Luxembourg, sourced from:
- **`public.lu` / `esante.lu`** and cross-border **Centre Antipoisons** (`8002 5500` toll-free 24/7),
  **`112`**, and **SOS Détresse (`45 45 45`)**.

Modules formalized:
1. **First-Aid Invariants (`public.lu`)**: PLS (*Position Latérale de Sécurité*) for
   unconscious breathing victims + `112`; strict bans on lay emesis and unsupervised
   milk/water ("le lait peut accélérer l'absorption").
2. **Button Battery & Wild Mushrooms**: immediate `112`/`8002 5500`, save mushroom
   remains separately in a paper bag/box for mycological ID.
3. **Luxembourgish (`lb`) Clause-Bounded Negation Safety (`nach` = "still")** — 14th European language!
-/

namespace ToxRules.Luxembourg

open ToxRules.UK
open ToxRules.Belgium

structure LuFirstAidGuidance where
  urgency : Urgency
  placeInPlsRecoveryPosition : Bool
  forbidLayEmesis : Bool
  forbidUnsupervisedMilkOrWater : Bool
  deriving DecidableEq, Repr, BEq

def evaluateLuFirstAid (unconsciousButBreathing : Bool) (otherRedFlag : Bool) : LuFirstAidGuidance :=
  { urgency := if unconsciousButBreathing || otherRedFlag then .emergency else .urgent
    placeInPlsRecoveryPosition := unconsciousButBreathing
    forbidLayEmesis := true
    forbidUnsupervisedMilkOrWater := true }

theorem lu_first_aid_invariants (unc rf : Bool) :
    Urgency.urgent ≤ (evaluateLuFirstAid unc rf).urgency ∧
    (unc = true → (evaluateLuFirstAid unc rf).urgency = .emergency ∧
                  (evaluateLuFirstAid unc rf).placeInPlsRecoveryPosition = true) ∧
    (evaluateLuFirstAid unc rf).forbidLayEmesis = true ∧
    (evaluateLuFirstAid unc rf).forbidUnsupervisedMilkOrWater = true := by
  cases unc <;> cases rf <;> decide

def triageLuButtonBattery (inp : UkButtonBatteryInput) : BeButtonBatteryGuidance :=
  triageBeButtonBattery inp

theorem lu_button_battery_infant_safe (inp : UkButtonBatteryInput) (h : inp.ageMonths < 12) :
    (triageLuButtonBattery inp).urgency = .emergency ∧
    (triageLuButtonBattery inp).allowHoneyEnRoute = false := by
  have hbe := be_button_battery_infant_safe inp h
  exact ⟨hbe.1, hbe.2.2.2⟩

/-! ## Luxembourgish (`lb`) Clause-Bounded Negation Safety (`nach` = "still") -/

def luxembourgishNegators : List String :=
  [ "net", "ni", "keen", "keng", "ouni" ]

def checkLuxembourgishNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ luxembourgishNegators then some token else none
  else none

def luxembourgishNegatorInClause (prefixTokens : List String) : Option String :=
  match checkLuxembourgishNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkLuxembourgishNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkLuxembourgishNegatorAt prefixTokens 3

/-- Safety theorem (14th European language): Luxembourgish `"nach"` ("still") NEVER negates a red flag. -/
theorem luxembourgish_nach_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ luxembourgishNegators) :
    luxembourgishNegatorInClause (xs ++ ["nach"]) = none := by
  have h1 : checkLuxembourgishNegatorAt (xs ++ ["nach"]) 1 = none := by
    unfold checkLuxembourgishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["nach"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["nach"])[(xs ++ ["nach"]).length - 1] = "nach" := by
      simp [List.getElem_append_right]
    have hnv : "nach" ∉ luxembourgishNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkLuxembourgishNegatorAt (xs ++ ["nach"]) d = none := by
    intro d hd
    unfold checkLuxembourgishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["nach"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["nach"])[(xs ++ ["nach"]).length - d] = xs[(xs ++ ["nach"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["nach"]).length - d] ∉ luxembourgishNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [luxembourgishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem luxembourgish_negation_examples :
    luxembourgishNegatorInClause ["hien", "ass", "nach"] = none ∧
    luxembourgishNegatorInClause ["hien", "ass", "net"] = some "net" := by
  decide

end ToxRules.Luxembourg
