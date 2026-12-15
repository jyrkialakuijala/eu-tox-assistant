import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Bulgarian Clinical Emergency Toxicology Rules (`BG` — UMBALSM N. I. Pirogov / `112`)

Formalizes clinical emergency toxicology rules for Bulgaria (`112`, Pirogov Sofia
Toxicology Clinic professionals-only, unverified BRC `0800 114 66` excluded):
1. *Пепелянка* (*Vipera ammodytes*): immobilize limb, remove jewelry, NO cut/suction/tourniquet/direct ice.
2. *Зелена мухоморка* (*Amanita phalloides*): `6–24 h` latency; NEVER induce vomiting in
   drowsy or unconscious victims (`bg_emesis_banned_if_impaired`).
3. *Плоска батерия* (button battery): immediate `112` / Pirogov paediatric ED, NO emesis,
   NO food or drink, never wait for symptoms.
4. **Bulgarian (`bg`) Clause-Bounded Negation Safety (`oshte` = *още* "still")** — 27th language!
-/

namespace ToxRules.Bulgaria

def bgEmesisAllowedForMushroom (fullyConscious : Bool) (withinTwoHours : Bool) : Bool :=
  fullyConscious && withinTwoHours

theorem bg_emesis_banned_if_impaired (c w : Bool) :
    c = false → bgEmesisAllowedForMushroom c w = false := by
  cases c <;> cases w <;> decide

structure BgButtonBatteryGuidance where
  urgency : Urgency
  forbidEmesis : Bool
  forbidFoodOrDrink : Bool
  waitForSymptoms : Bool
  deriving DecidableEq, Repr, BEq

def triageBgButtonBattery : BgButtonBatteryGuidance :=
  { urgency := .emergency
    forbidEmesis := true
    forbidFoodOrDrink := true
    waitForSymptoms := false }

theorem bg_button_battery_invariants :
    triageBgButtonBattery.urgency = .emergency ∧
    triageBgButtonBattery.forbidEmesis = true ∧
    triageBgButtonBattery.forbidFoodOrDrink = true ∧
    triageBgButtonBattery.waitForSymptoms = false := by
  decide

/-! ## Bulgarian (`bg`) Clause-Bounded Negation Safety (`oshte` = *още* "still") -/

def bulgarianNegators : List String :=
  [ "ne", "nikoga", "nikakav", "nikakva", "bez", "nito" ]

def checkBulgarianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ bulgarianNegators then some token else none
  else none

def bulgarianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkBulgarianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkBulgarianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkBulgarianNegatorAt prefixTokens 3

/-- Safety theorem (27th European language): Bulgarian `"oshte"` (*още* = "still") NEVER negates. -/
theorem bulgarian_oshte_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ bulgarianNegators) :
    bulgarianNegatorInClause (xs ++ ["oshte"]) = none := by
  have h1 : checkBulgarianNegatorAt (xs ++ ["oshte"]) 1 = none := by
    unfold checkBulgarianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["oshte"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["oshte"])[(xs ++ ["oshte"]).length - 1] = "oshte" := by
      simp [List.getElem_append_right]
    have hnv : "oshte" ∉ bulgarianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkBulgarianNegatorAt (xs ++ ["oshte"]) d = none := by
    intro d hd
    unfold checkBulgarianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["oshte"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["oshte"])[(xs ++ ["oshte"]).length - d] = xs[(xs ++ ["oshte"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["oshte"]).length - d] ∉ bulgarianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [bulgarianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem bulgarian_negation_examples :
    bulgarianNegatorInClause ["toi", "oshte", "e"] = none ∧
    bulgarianNegatorInClause ["toi", "ne", "e"] = some "ne" := by
  decide

end ToxRules.Bulgaria
