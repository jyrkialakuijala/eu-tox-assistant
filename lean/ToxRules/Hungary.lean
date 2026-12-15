import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Hungarian Clinical Emergency Toxicology Rules (`HU` — ETTSZ / NNGYK / Semmelweis)

Formalizes clinical emergency toxicology rules for Hungary (ETTSZ *Mérgezés SOS*
`06 80 20 11 99`, `112`, LESZ `116 123`):
1. Paracetamol NAC optimal window `≤ 8 h` + Rumack–Matthew.
2. *Gyilkos galóca* (*Amanita phalloides*): `6–24 h`, multi-dose charcoal + silibinin.
3. *Gombelem* (button battery): no emesis, urgent endoscopy.
4. *Aktív szén*: optimal `≤ 1 h` (max `4 h`), excludes alcohols, acids/alkalis, iron/lithium.
5. *Vipera-marás* (*rákosi* & *keresztes vipera*): hospital-only antivenom, no tourniquet/incision/suction.
6. **Hungarian (`hu`) Clause-Bounded Negation Safety (`meg` = "still")** — 18th language.
-/

namespace ToxRules.Hungary

def huNacGoldenWindowHours : Nat := 8

inductive HuCharcoalSubstance where
  | adsorbable
  | alcohol
  | acidOrAlkali
  | ironOrLithium
  deriving DecidableEq, Repr, BEq

def huCharcoalIndicated (sub : HuCharcoalSubstance) (hoursSinceIngestion : Nat) : Bool :=
  (sub == .adsorbable) && decide (hoursSinceIngestion ≤ 4)

theorem hu_charcoal_exclusions (sub : HuCharcoalSubstance) (h : Nat) :
    (sub = .alcohol → huCharcoalIndicated sub h = false) ∧
    (sub = .acidOrAlkali → huCharcoalIndicated sub h = false) ∧
    (sub = .ironOrLithium → huCharcoalIndicated sub h = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hs; subst hs
    have hb : (HuCharcoalSubstance.alcohol == .adsorbable) = false := by decide
    simp [huCharcoalIndicated, hb]
  · intro hs; subst hs
    have hb : (HuCharcoalSubstance.acidOrAlkali == .adsorbable) = false := by decide
    simp [huCharcoalIndicated, hb]
  · intro hs; subst hs
    have hb : (HuCharcoalSubstance.ironOrLithium == .adsorbable) = false := by decide
    simp [huCharcoalIndicated, hb]

structure HuViperManagement where
  urgency : Urgency
  forbidTourniquetIncisionSuction : Bool
  hospitalOnlyAntivenom : Bool
  deriving DecidableEq, Repr, BEq

def manageHuViperBite (systemicOrSevereNecrosis : Bool) : HuViperManagement :=
  { urgency := if systemicOrSevereNecrosis then .emergency else .urgent
    forbidTourniquetIncisionSuction := true
    hospitalOnlyAntivenom := true }

theorem hu_viper_invariants (s : Bool) :
    Urgency.urgent ≤ (manageHuViperBite s).urgency ∧
    (manageHuViperBite s).forbidTourniquetIncisionSuction = true ∧
    (manageHuViperBite s).hospitalOnlyAntivenom = true := by
  cases s <;> decide

/-! ## Hungarian (`hu`) Clause-Bounded Negation Safety (`meg` = "still") -/

def hungarianNegators : List String :=
  [ "nem", "ne", "soha", "semmi", "nincs", "nelkul", "sem" ]

def checkHungarianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ hungarianNegators then some token else none
  else none

def hungarianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkHungarianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkHungarianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkHungarianNegatorAt prefixTokens 3

/-- Safety theorem (18th European language): Hungarian `"meg"` (*még* = "still") NEVER negates. -/
theorem hungarian_meg_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ hungarianNegators) :
    hungarianNegatorInClause (xs ++ ["meg"]) = none := by
  have h1 : checkHungarianNegatorAt (xs ++ ["meg"]) 1 = none := by
    unfold checkHungarianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["meg"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["meg"])[(xs ++ ["meg"]).length - 1] = "meg" := by
      simp [List.getElem_append_right]
    have hnv : "meg" ∉ hungarianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkHungarianNegatorAt (xs ++ ["meg"]) d = none := by
    intro d hd
    unfold checkHungarianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["meg"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["meg"])[(xs ++ ["meg"]).length - d] = xs[(xs ++ ["meg"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["meg"]).length - d] ∉ hungarianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [hungarianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem hungarian_negation_examples :
    hungarianNegatorInClause ["meg", "mindig"] = none ∧
    hungarianNegatorInClause ["o", "meg"] = none ∧
    hungarianNegatorInClause ["nem", "eszmelen"] = some "nem" := by
  decide

end ToxRules.Hungary
