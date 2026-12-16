import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.India

/-!
# Sri Lankan Clinical Emergency Toxicology Rules (`LK` — Suwa Seriya `1990` / Colombo NPIC)

Formalizes clinical emergency toxicology rules for Sri Lanka (Suwa Seriya `1990`, National
Poisons Information Centre Colombo `011-2686143`, `health.gov.lk`):
1. Eddleston organophosphate doubling atropinization (`2 → 4 → 8 → 16 mg`) & yellow oleander
   (*kaneru*) cardiotoxicity invariants;
2. **Hump-nosed pit viper (*Hypnale hypnale*)** safety invariant: Indian polyvalent ASV does
   NOT neutralize *Hypnale* venom (supportive AKI/coagulopathy management without futile ASV);
3. **Sinhala (`si`) Clause-Bounded Negation Safety (`thama` = *තාම* "still")** — 72nd language!
-/

namespace ToxRules.SriLanka

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore
open ToxRules.India

structure HypnaleViperGuidance where
  urgency : Urgency
  indianPolyvalentAsvEffective : Bool  -- ALWAYS false for Hypnale hypnale!
  monitorAkiAndCoagulopathy : Bool
  forbidPressureBandage : Bool
  deriving DecidableEq, Repr, BEq

def triageHypnaleViper : HypnaleViperGuidance :=
  { urgency := .emergency
    indianPolyvalentAsvEffective := false
    monitorAkiAndCoagulopathy := true
    forbidPressureBandage := true }

theorem lk_routing_and_clinical_invariants :
    directoryLK.medicalEmergencyNumber = "1990" ∧
    "1990" ∈ allowedNumberDigits (some directoryLK) ∧
    "0112686143" ∈ allowedNumberDigits (some directoryLK) ∧
    "94112686143" ∈ allowedNumberDigits (some directoryLK) ∧
    triageHypnaleViper.indianPolyvalentAsvEffective = false ∧
    triageYellowOleander.continuousEcgAndPotassiumMonitoring = true := by
  decide

/-! ## Sinhala (`si`) Clause-Bounded Negation Safety (`thama` = *තාම* "still") -/

def sinhalaNegators : List String :=
  [ "nae", "naehae", "epa", "nathi", "nowei", "nomatha" ]

def checkSinhalaNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ sinhalaNegators then some token else none
  else none

def sinhalaNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSinhalaNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSinhalaNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSinhalaNegatorAt prefixTokens 3

/-- Safety theorem (72nd language): Affirmative Sinhala `"thama"` (*තාම* = "still") NEVER negates. -/
theorem sinhala_thama_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ sinhalaNegators) :
    sinhalaNegatorInClause (xs ++ ["thama"]) = none := by
  have h1 : checkSinhalaNegatorAt (xs ++ ["thama"]) 1 = none := by
    unfold checkSinhalaNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["thama"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["thama"])[(xs ++ ["thama"]).length - 1] = "thama" := by
      simp [List.getElem_append_right]
    have hnv : "thama" ∉ sinhalaNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSinhalaNegatorAt (xs ++ ["thama"]) d = none := by
    intro d hd
    unfold checkSinhalaNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["thama"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["thama"])[(xs ++ ["thama"]).length - d] =
                  xs[(xs ++ ["thama"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["thama"]).length - d] ∉ sinhalaNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [sinhalaNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem sinhala_negation_examples :
    sinhalaNegatorInClause ["lamaya", "thama"] = none ∧
    sinhalaNegatorInClause ["lamaya", "naehae"] = some "naehae" := by
  decide

end ToxRules.SriLanka
