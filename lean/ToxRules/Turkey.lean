import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Turkish Clinical Emergency Toxicology Rules (`TR` — UZEM `114` / Acil `112`)

Formalizes clinical emergency toxicology rules for Turkey (`saglik.gov.tr`, 24/7 national
UZEM *Ulusal Zehir Danışma Merkezi* `114`, Emergency `112`):
1. Core UZEM first-aid invariants: never wait for symptoms, strict lay emesis ban
   (`allowLayEmesis = false`), preserve substance/mushroom packaging, and scorpion/snake
   (*akrep/yılan*) escalation.
2. **Turkish (`tr`) Clause-Bounded Negation Safety (`hala` = *hâlâ* "still")** — 31st language!
-/

namespace ToxRules.Turkey

open ToxRules.AfricaMiddleEastCore

structure TrUzemGuidance where
  urgency : Urgency
  waitForSymptoms : Bool
  allowLayEmesis : Bool
  preservePackagingOrSample : Bool
  deriving DecidableEq, Repr, BEq

def triageTrPoisoning (vitalThreat : Bool) : TrUzemGuidance :=
  { urgency := if vitalThreat then .emergency else .urgent
    waitForSymptoms := false
    allowLayEmesis := false
    preservePackagingOrSample := true }

theorem tr_uzem_first_aid_invariants (v : Bool) :
    Urgency.urgent ≤ (triageTrPoisoning v).urgency ∧
    (v = true → (triageTrPoisoning v).urgency = .emergency) ∧
    (triageTrPoisoning v).waitForSymptoms = false ∧
    (triageTrPoisoning v).allowLayEmesis = false ∧
    (triageTrPoisoning v).preservePackagingOrSample = true := by
  cases v <;> decide

/-! ## Turkish (`tr`) Clause-Bounded Negation Safety (`hala` = *hâlâ* "still") -/

def turkishNegators : List String :=
  [ "degil", "yok", "hayir", "hic", "asla", "olmadan", "ne" ]

def checkTurkishNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ turkishNegators then some token else none
  else none

def turkishNegatorInClause (prefixTokens : List String) : Option String :=
  match checkTurkishNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkTurkishNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkTurkishNegatorAt prefixTokens 3

/-- Safety theorem (31st language): Turkish `"hala"` (*hâlâ* = "still") NEVER negates a red flag. -/
theorem turkish_hala_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ turkishNegators) :
    turkishNegatorInClause (xs ++ ["hala"]) = none := by
  have h1 : checkTurkishNegatorAt (xs ++ ["hala"]) 1 = none := by
    unfold checkTurkishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["hala"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["hala"])[(xs ++ ["hala"]).length - 1] = "hala" := by
      simp [List.getElem_append_right]
    have hnv : "hala" ∉ turkishNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkTurkishNegatorAt (xs ++ ["hala"]) d = none := by
    intro d hd
    unfold checkTurkishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["hala"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["hala"])[(xs ++ ["hala"]).length - d] = xs[(xs ++ ["hala"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["hala"]).length - d] ∉ turkishNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [turkishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem turkish_negation_examples :
    turkishNegatorInClause ["hasta", "hala"] = none ∧
    turkishNegatorInClause ["bilinci", "kapali", "degil"] = some "degil" := by
  decide

end ToxRules.Turkey
