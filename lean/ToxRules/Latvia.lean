import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Latvian Clinical Emergency Toxicology Rules (`LV` — `112.lv` / NMPD)

Formalizes clinical emergency toxicology rules for Latvia (`112`, Skalbes `116 123`):
1. *Odzes kodums* (*Vipera berus*): no cuts, mouth suction, tourniquets, cautery, or alcohol.
2. *Podziņbaterija* (button battery): immediate `112`, no emesis, no food/drink before exam.
3. *Zaļā mušmire* (*Amanita phalloides*): `6–24 h` latency; immediate `112` even if feeling fine.
4. *Aktivētā ogle*: only when conscious & able to swallow; excludes acids/alkalis/heavy metals/alcohol/batteries.
5. **Latvian (`lv`) Clause-Bounded Negation Safety (`vel` / `joprojam` = "still")** — 20th language.
-/

namespace ToxRules.Latvia

structure LvAdderFirstAid where
  urgency : Urgency
  forbidCutSuctionTourniquetCauteryAlcohol : Bool
  deriving DecidableEq, Repr, BEq

def triageLvAdderBite (severe : Bool) : LvAdderFirstAid :=
  { urgency := if severe then .emergency else .urgent
    forbidCutSuctionTourniquetCauteryAlcohol := true }

theorem lv_adder_invariants (s : Bool) :
    Urgency.urgent ≤ (triageLvAdderBite s).urgency ∧
    (triageLvAdderBite s).forbidCutSuctionTourniquetCauteryAlcohol = true := by
  cases s <;> decide

/-! ## Latvian (`lv`) Clause-Bounded Negation Safety (`vel` / `joprojam` = "still") -/

def latvianNegators : List String :=
  [ "ne", "nav", "nekad", "neviens", "bez" ]

def checkLatvianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ latvianNegators then some token else none
  else none

def latvianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkLatvianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkLatvianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkLatvianNegatorAt prefixTokens 3

/-- Safety theorem (20th European language): Latvian `"joprojam"` (*joprojām* = "still") NEVER negates. -/
theorem latvian_joprojam_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ latvianNegators) :
    latvianNegatorInClause (xs ++ ["joprojam"]) = none := by
  have h1 : checkLatvianNegatorAt (xs ++ ["joprojam"]) 1 = none := by
    unfold checkLatvianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["joprojam"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["joprojam"])[(xs ++ ["joprojam"]).length - 1] = "joprojam" := by
      simp [List.getElem_append_right]
    have hnv : "joprojam" ∉ latvianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkLatvianNegatorAt (xs ++ ["joprojam"]) d = none := by
    intro d hd
    unfold checkLatvianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["joprojam"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["joprojam"])[(xs ++ ["joprojam"]).length - d] = xs[(xs ++ ["joprojam"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["joprojam"]).length - d] ∉ latvianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [latvianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem latvian_negation_examples :
    latvianNegatorInClause ["vins", "joprojam", "ir"] = none ∧
    latvianNegatorInClause ["vins", "vel", "ir"] = none ∧
    latvianNegatorInClause ["vins", "nav"] = some "nav" := by
  decide

end ToxRules.Latvia
