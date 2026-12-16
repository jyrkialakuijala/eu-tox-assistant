import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Chinese Clinical Emergency Toxicology Rules (`CN` — Ambulance `120` / China CDC NPCC)

Formalizes clinical emergency toxicology rules for Mainland China (Ambulance `120`, China CDC
National Poison Control Center `010-83132345`), tetramine (*Dushuqiang*) refractory seizure
emergency & paraquat oxygen-avoidance invariants, and **Mandarin Chinese (`zh`) Clause-Bounded
Negation Safety (`hai` = *还* "still")** — 69th language!
-/

namespace ToxRules.China

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem cn_routing_120_and_cdc_invariants :
    directoryCN.medicalEmergencyNumber = "120" ∧
    "120" ∈ allowedNumberDigits (some directoryCN) ∧
    "01083132345" ∈ allowedNumberDigits (some directoryCN) ∧
    "861083132345" ∈ allowedNumberDigits (some directoryCN) ∧
    (triageParaquat 95).allowSupplementalOxygen = false := by
  decide

/-- Tetramine (*Dushuqiang*, tetramethylenedisulfotetramine — banned GABA-A antagonist
    rodenticide): ALWAYS forces emergency, bans lay emesis, mandates benzodiazepine / airway
    control for refractory status epilepticus. -/
structure TetramineGuidance where
  urgency : Urgency
  allowLayEmesis : Bool
  refractorySeizureAirwayPrep : Bool
  deriving DecidableEq, Repr, BEq

def triageTetramine : TetramineGuidance :=
  { urgency := .emergency, allowLayEmesis := false, refractorySeizureAirwayPrep := true }

theorem cn_tetramine_rodenticide_invariants :
    triageTetramine.urgency = .emergency ∧
    triageTetramine.allowLayEmesis = false ∧
    triageTetramine.refractorySeizureAirwayPrep = true := by
  decide

/-! ## Mandarin Chinese (`zh`) Clause-Bounded Negation Safety (`hai` = *还* "still") -/

def mandarinNegators : List String :=
  [ "bu", "mei", "meiyou", "bushi", "bie", "wu", "fei" ]

def checkMandarinNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ mandarinNegators then some token else none
  else none

def mandarinNegatorInClause (prefixTokens : List String) : Option String :=
  match checkMandarinNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkMandarinNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkMandarinNegatorAt prefixTokens 3

/-- Safety theorem (69th language): Affirmative Mandarin `"hai"` (*还* = "still") NEVER negates. -/
theorem mandarin_hai_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ mandarinNegators) :
    mandarinNegatorInClause (xs ++ ["hai"]) = none := by
  have h1 : checkMandarinNegatorAt (xs ++ ["hai"]) 1 = none := by
    unfold checkMandarinNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["hai"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["hai"])[(xs ++ ["hai"]).length - 1] = "hai" := by
      simp [List.getElem_append_right]
    have hnv : "hai" ∉ mandarinNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkMandarinNegatorAt (xs ++ ["hai"]) d = none := by
    intro d hd
    unfold checkMandarinNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["hai"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["hai"])[(xs ++ ["hai"]).length - d] =
                  xs[(xs ++ ["hai"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["hai"]).length - d] ∉ mandarinNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [mandarinNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem mandarin_negation_examples :
    mandarinNegatorInClause ["haizi", "hai"] = none ∧
    mandarinNegatorInClause ["haizi", "mei"] = some "mei" := by
  decide

end ToxRules.China
