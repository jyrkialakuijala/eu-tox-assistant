import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Croatian Clinical Emergency Toxicology Rules (`HR` — IMI Centar za kontrolu otrovanja)

Formalizes clinical emergency toxicology rules for Croatia (`imi.hr`, `01 2348 342`,
`112` / `194`, KBC Zagreb crisis `01 2376 470`):
1. *Poskok / riđovka* (*Vipera ammodytes*, *V. berus*): immobilize limb, remove rings/watches,
   NO tourniquet, NO cutting/burning, NO mouth suction, NO alcohol.
2. *Zelena pupavka* (*Amanita phalloides*, `6–24 h` latency) & *gumbasta baterija* (`2 h`
   oesophageal perforation, no emesis, never wait for symptoms).
3. **Croatian (`hr`) Clause-Bounded Negation Safety (`jos` = *još* "still")** — 24th language.
-/

namespace ToxRules.Croatia

structure HrViperFirstAid where
  urgency : Urgency
  immobilizeAndRemoveRings : Bool
  forbidTourniquetCutBurnSuctionAlcohol : Bool
  deriving DecidableEq, Repr, BEq

def triageHrViperBite (systemic : Bool) : HrViperFirstAid :=
  { urgency := if systemic then .emergency else .urgent
    immobilizeAndRemoveRings := true
    forbidTourniquetCutBurnSuctionAlcohol := true }

theorem hr_viper_invariants (s : Bool) :
    Urgency.urgent ≤ (triageHrViperBite s).urgency ∧
    (triageHrViperBite s).immobilizeAndRemoveRings = true ∧
    (triageHrViperBite s).forbidTourniquetCutBurnSuctionAlcohol = true := by
  cases s <;> decide

/-! ## Croatian (`hr`) Clause-Bounded Negation Safety (`jos` = *još* "still") -/

def croatianNegators : List String :=
  [ "ne", "nije", "nikad", "nikada", "nijedan", "bez", "niti" ]

def checkCroatianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ croatianNegators then some token else none
  else none

def croatianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkCroatianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkCroatianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkCroatianNegatorAt prefixTokens 3

/-- Safety theorem (24th European language): Croatian `"jos"` (*još* = "still") NEVER negates. -/
theorem croatian_jos_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ croatianNegators) :
    croatianNegatorInClause (xs ++ ["jos"]) = none := by
  have h1 : checkCroatianNegatorAt (xs ++ ["jos"]) 1 = none := by
    unfold checkCroatianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["jos"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["jos"])[(xs ++ ["jos"]).length - 1] = "jos" := by
      simp [List.getElem_append_right]
    have hnv : "jos" ∉ croatianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkCroatianNegatorAt (xs ++ ["jos"]) d = none := by
    intro d hd
    unfold checkCroatianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["jos"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["jos"])[(xs ++ ["jos"]).length - d] = xs[(xs ++ ["jos"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["jos"]).length - d] ∉ croatianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [croatianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem croatian_negation_examples :
    croatianNegatorInClause ["on", "je", "jos"] = none ∧
    croatianNegatorInClause ["on", "nije"] = some "nije" := by
  decide

end ToxRules.Croatia
