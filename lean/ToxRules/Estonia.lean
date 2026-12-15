import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.DoseAssessment

/-!
# Estonian Clinical Emergency Toxicology Rules (`EE` — Terviseamet Mürgistusteabekeskus `16662.ee`)

Formalizes clinical emergency toxicology rules for Estonia (`16662` / `+372 794 3794`, `112`):
1. *Aktiivsüsi* (activated charcoal): optimal within `30 min`, `1 g/kg` child / `50 g` adult
   (`≈ 200 × 250 mg` tablets — proves `2` standard tablets `0.5 g` is `< 1%` of an adult `50 g`
   dose!), ALWAYS consult `16662` first.
2. *Nööppatarei* (button battery): `112` / ED, no emesis; *rästik* (adder): no suction/tourniquet/incision.
3. **Estonian (`et`) Clause-Bounded Negation Safety (`veel` = "still")** — 19th language.
-/

namespace ToxRules.Estonia

open ToxRules.DoseAssessment

def eeCharcoalOptimalMin : Nat := 30
def eeCharcoalAdultDoseKg : Q := grams 50
def eeCharcoalTwoStandardTabletsKg : Q := ⟨5, 10000, by omega⟩  -- 2 × 250 mg = 0.5 g

/-- Exact rational proof (`16662.ee`): 2 standard `250 mg` charcoal tablets (`0.5 g`) is
    literally `1/100` of Estonia's `50 g` adult dose (`100 × 0.5 g = 50 g`). -/
theorem ee_two_tablets_is_one_hundredth_of_adult_charcoal :
    Q.equiv (Q.ofNat 100 * eeCharcoalTwoStandardTabletsKg) eeCharcoalAdultDoseKg ∧
    eeCharcoalTwoStandardTabletsKg < eeCharcoalAdultDoseKg := by
  decide

def eeAdderForbidSuctionTourniquetIncision : Bool := true
def eeButtonBatteryUrgency : Urgency := .emergency
def eeButtonBatteryAllowEmesis : Bool := false

theorem ee_first_aid_invariants :
    eeAdderForbidSuctionTourniquetIncision = true ∧
    eeButtonBatteryUrgency = .emergency ∧
    eeButtonBatteryAllowEmesis = false := by
  decide

/-! ## Estonian (`et`) Clause-Bounded Negation Safety (`veel` = "still") -/

def estonianNegators : List String :=
  [ "ei", "mitte", "kunagi", "pole", "ilma", "ukski" ]

def checkEstonianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ estonianNegators then some token else none
  else none

def estonianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkEstonianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkEstonianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkEstonianNegatorAt prefixTokens 3

/-- Safety theorem (19th European language): Estonian `"veel"` ("still") NEVER negates. -/
theorem estonian_veel_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ estonianNegators) :
    estonianNegatorInClause (xs ++ ["veel"]) = none := by
  have h1 : checkEstonianNegatorAt (xs ++ ["veel"]) 1 = none := by
    unfold checkEstonianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["veel"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["veel"])[(xs ++ ["veel"]).length - 1] = "veel" := by
      simp [List.getElem_append_right]
    have hnv : "veel" ∉ estonianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkEstonianNegatorAt (xs ++ ["veel"]) d = none := by
    intro d hd
    unfold checkEstonianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["veel"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["veel"])[(xs ++ ["veel"]).length - d] = xs[(xs ++ ["veel"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["veel"]).length - d] ∉ estonianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [estonianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem estonian_negation_examples :
    estonianNegatorInClause ["ta", "on", "veel"] = none ∧
    estonianNegatorInClause ["ta", "ei", "ole"] = some "ei" := by
  decide

end ToxRules.Estonia
