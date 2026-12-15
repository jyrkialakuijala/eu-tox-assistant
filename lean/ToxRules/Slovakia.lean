import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Slovak Clinical Emergency Toxicology Rules (`SK` — NTIC Bratislava / UNB)

Formalizes clinical emergency toxicology rules for Slovakia (`ntic.sk`, 24/7 lines
`02 5477 4166` and `0911 166 066`, `112`, crisis line `0800 800 566`):
1. *Zmija severná* (*Vipera berus*): no tourniquet (*zaškrcovadlo*), incisions, or suction.
2. *Gombíková batéria* & *Aktívne uhlie*: charcoal explicitly contraindicated in button
   batteries, acids, and alkalis (`sk_charcoal_exclusions`).
3. **Slovak (`sk`) Clause-Bounded Negation Safety (`este` = "still")** — 17th language.
-/

namespace ToxRules.Slovakia

inductive SkExposure where
  | adsorbableDrug
  | buttonBattery
  | acidOrAlkali
  deriving DecidableEq, Repr, BEq

def skCharcoalAllowed (e : SkExposure) : Bool := e == .adsorbableDrug

theorem sk_charcoal_excludes_batteries_and_caustics :
    skCharcoalAllowed .buttonBattery = false ∧
    skCharcoalAllowed .acidOrAlkali = false := by
  decide

structure SkViperFirstAid where
  urgency : Urgency
  forbidTourniquetIncisionSuction : Bool
  deriving DecidableEq, Repr, BEq

def triageSkViperBite (systemic : Bool) : SkViperFirstAid :=
  { urgency := if systemic then .emergency else .urgent
    forbidTourniquetIncisionSuction := true }

theorem sk_viper_invariants (s : Bool) :
    Urgency.urgent ≤ (triageSkViperBite s).urgency ∧
    (triageSkViperBite s).forbidTourniquetIncisionSuction = true := by
  cases s <;> decide

/-! ## Slovak (`sk`) Clause-Bounded Negation Safety (`este` = "still") -/

def slovakNegators : List String :=
  [ "nie", "nikdy", "ziadny", "ziadna", "ziadne", "bez", "ani" ]

def checkSlovakNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ slovakNegators then some token else none
  else none

def slovakNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSlovakNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSlovakNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSlovakNegatorAt prefixTokens 3

/-- Safety theorem (17th European language): Slovak `"este"` (*ešte* = "still") NEVER negates. -/
theorem slovak_este_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ slovakNegators) :
    slovakNegatorInClause (xs ++ ["este"]) = none := by
  have h1 : checkSlovakNegatorAt (xs ++ ["este"]) 1 = none := by
    unfold checkSlovakNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["este"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["este"])[(xs ++ ["este"]).length - 1] = "este" := by
      simp [List.getElem_append_right]
    have hnv : "este" ∉ slovakNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSlovakNegatorAt (xs ++ ["este"]) d = none := by
    intro d hd
    unfold checkSlovakNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["este"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["este"])[(xs ++ ["este"]).length - d] = xs[(xs ++ ["este"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["este"]).length - d] ∉ slovakNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [slovakNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem slovak_negation_examples :
    slovakNegatorInClause ["je", "este"] = none ∧
    slovakNegatorInClause ["nie", "je"] = some "nie" := by
  decide

end ToxRules.Slovakia
