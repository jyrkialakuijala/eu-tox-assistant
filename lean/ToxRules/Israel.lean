import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Israeli Clinical Emergency Toxicology Rules (`IL` — National Poison Information Center, Rambam)

Formalizes clinical emergency toxicology rules for Israel (`04 777 1900`, MDA `101`, ERAN `1201`):
1. ***Daboia palaestinae* (Palestine Viper)**: hemotoxic envenomation → `Urgency.emergency`
   (`101`), immobilize limb, NO tourniquet/incision/suction/pressure bandage, hospital antivenom.
2. **Deathstalker (*Leiurus quinquestriatus*) & *Androctonus* Scorpions**: high paediatric
   neurotoxic/autonomic risk → early hospital evaluation, prazosin/antivenom for Grade 2–3.
3. **Hebrew (`he`) Clause-Bounded Negation Safety (`adayin` = *עדיין* "still")** — 30th language!
-/

namespace ToxRules.Israel

open ToxRules.AfricaMiddleEastCore

theorem il_daboia_palaestinae_invariants (wbctClotted : Option Bool) (severe : Bool) :
    let inp : AmeSnakebiteInput :=
      { syndrome := .hemotoxic, wbct20Clotted := wbctClotted,
        descendingCranialPalsy := false, severeLocalOrSystemic := severe }
    (triageAmeSnakebite inp).urgency = .emergency ∧
    (triageAmeSnakebite inp).forbidTourniquetCutSuction = true ∧
    (triageAmeSnakebite inp).forbidPressureBandage = true := by
  have h := ame_snakebite_wbct20_and_syndromic_invariants
    { syndrome := .hemotoxic, wbct20Clotted := wbctClotted,
      descendingCranialPalsy := false, severeLocalOrSystemic := severe }
  exact ⟨h.1, h.2.1, h.2.2.2.2.2 (Or.inr rfl)⟩

/-! ## Hebrew (`he`) Clause-Bounded Negation Safety (`adayin` = *עדיין* "still") -/

def hebrewNegators : List String :=
  [ "lo", "ein", "afpaam", "bli", "lelo", "al" ]

def checkHebrewNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ hebrewNegators then some token else none
  else none

def hebrewNegatorInClause (prefixTokens : List String) : Option String :=
  match checkHebrewNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkHebrewNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkHebrewNegatorAt prefixTokens 3

/-- Safety theorem (30th language!): Hebrew `"adayin"` (*עדיין* = "still") NEVER negates. -/
theorem hebrew_adayin_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ hebrewNegators) :
    hebrewNegatorInClause (xs ++ ["adayin"]) = none := by
  have h1 : checkHebrewNegatorAt (xs ++ ["adayin"]) 1 = none := by
    unfold checkHebrewNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["adayin"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["adayin"])[(xs ++ ["adayin"]).length - 1] = "adayin" := by
      simp [List.getElem_append_right]
    have hnv : "adayin" ∉ hebrewNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkHebrewNegatorAt (xs ++ ["adayin"]) d = none := by
    intro d hd
    unfold checkHebrewNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["adayin"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["adayin"])[(xs ++ ["adayin"]).length - d] = xs[(xs ++ ["adayin"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["adayin"]).length - d] ∉ hebrewNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [hebrewNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem hebrew_negation_examples :
    hebrewNegatorInClause ["hu", "adayin"] = none ∧
    hebrewNegatorInClause ["hu", "lo"] = some "lo" := by
  decide

end ToxRules.Israel
