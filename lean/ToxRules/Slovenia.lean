import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Slovenian Clinical Emergency Toxicology Rules (`SI` — UKC Ljubljana `ktf.si`)

Formalizes clinical emergency toxicology rules for Slovenia (`112`, UKC Ljubljana
professionals-only centre, Samarijan `116 123`):
1. *Modras / gad* (*Vipera ammodytes*, *V. berus*): call `112`, DO NOT catch or photograph
   the snake, remove rings/watches, NO tight bandage/tourniquet/cut/suction; antivenom
   (UKC Ljubljana / UKC Maribor) only for rapid oedema progression or systemic signs.
2. *Zelena mušnica* (*Amanita phalloides*) / *čemaž* plant confusion & *gumbasta baterija*.
3. **Slovenian (`sl`) Clause-Bounded Negation Safety (`se` = *še* "still")** — 25th language.
-/

namespace ToxRules.Slovenia

structure SiViperFirstAid where
  urgency : Urgency
  forbidCatchingOrPhotographingSnake : Bool
  forbidTightBandageCutSuction : Bool
  antivenomOnlyIfProgressiveOrSystemic : Bool
  deriving DecidableEq, Repr, BEq

def triageSiViperBite (progressiveOrSystemic : Bool) : SiViperFirstAid :=
  { urgency := if progressiveOrSystemic then .emergency else .urgent
    forbidCatchingOrPhotographingSnake := true
    forbidTightBandageCutSuction := true
    antivenomOnlyIfProgressiveOrSystemic := true }

theorem si_viper_invariants (p : Bool) :
    Urgency.urgent ≤ (triageSiViperBite p).urgency ∧
    (triageSiViperBite p).forbidCatchingOrPhotographingSnake = true ∧
    (triageSiViperBite p).forbidTightBandageCutSuction = true := by
  cases p <;> decide

/-! ## Slovenian (`sl`) Clause-Bounded Negation Safety (`se` = *še* "still") -/

def slovenianNegators : List String :=
  [ "ne", "ni", "nikoli", "noben", "nobena", "brez", "niti" ]

def checkSlovenianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ slovenianNegators then some token else none
  else none

def slovenianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSlovenianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSlovenianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSlovenianNegatorAt prefixTokens 3

/-- Safety theorem (25th European language): Slovenian `"se"` (*še* = "still") NEVER negates. -/
theorem slovenian_se_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ slovenianNegators) :
    slovenianNegatorInClause (xs ++ ["se"]) = none := by
  have h1 : checkSlovenianNegatorAt (xs ++ ["se"]) 1 = none := by
    unfold checkSlovenianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["se"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["se"])[(xs ++ ["se"]).length - 1] = "se" := by
      simp [List.getElem_append_right]
    have hnv : "se" ∉ slovenianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSlovenianNegatorAt (xs ++ ["se"]) d = none := by
    intro d hd
    unfold checkSlovenianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["se"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["se"])[(xs ++ ["se"]).length - d] = xs[(xs ++ ["se"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["se"]).length - d] ∉ slovenianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [slovenianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem slovenian_negation_examples :
    slovenianNegatorInClause ["on", "je", "se"] = none ∧
    slovenianNegatorInClause ["on", "ni"] = some "ni" := by
  decide

end ToxRules.Slovenia
