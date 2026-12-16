import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Fijian Clinical Emergency Toxicology Rules (`FJ` — `911` / `910` & Pacific Ciguatera)

Formalizes clinical emergency routing for Fiji (`911` / NFA `910`), **Pacific Ciguatera
Reef-Fish Poisoning** (*Gambierdiscus* heat-stable ciguatoxin — cooking NEVER destroys toxin,
cold allodynia + bradycardia/hypotension → supportive/atropine care, no lay emesis), and
**Fijian (`fj`) Clause-Bounded Negation Safety (`se` = "still")** — 83rd language!
-/

namespace ToxRules.Fiji

open ToxRules.Routing

structure CiguateraGuidance where
  urgency : Urgency
  cookingDestroysToxin : Bool          -- ALWAYS false (ciguatoxin is heat- and freeze-stable!)
  monitorBradycardiaHypotension : Bool -- Cardiovascular instability requires ECG/atropine
  allowLayEmesis : Bool
  deriving DecidableEq, Repr, BEq

def triagePacificCiguatera (cardioOrNeuroSevere : Bool) : CiguateraGuidance :=
  { urgency := if cardioOrNeuroSevere then .emergency else .urgent
    cookingDestroysToxin := false
    monitorBradycardiaHypotension := true
    allowLayEmesis := false }

theorem fj_routing_and_ciguatera_invariants (sev : Bool) :
    directoryFJ.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryFJ) ∧
    "910" ∈ allowedNumberDigits (some directoryFJ) ∧
    (triagePacificCiguatera sev).cookingDestroysToxin = false ∧
    (triagePacificCiguatera sev).monitorBradycardiaHypotension = true ∧
    (triagePacificCiguatera sev).allowLayEmesis = false ∧
    (sev = true → (triagePacificCiguatera sev).urgency = .emergency) := by
  cases sev <;> decide

/-! ## Fijian (`fj`) Clause-Bounded Negation Safety (`se` = "still") -/

def fijianNegators : List String :=
  [ "sega", "kua", "kakua", "tawa", "sega-ni" ]

def checkFijianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ fijianNegators then some token else none
  else none

def fijianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkFijianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkFijianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkFijianNegatorAt prefixTokens 3

/-- Safety theorem (83rd language): Affirmative Fijian `"se"` ("still") NEVER negates. -/
theorem fijian_se_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ fijianNegators) :
    fijianNegatorInClause (xs ++ ["se"]) = none := by
  have h1 : checkFijianNegatorAt (xs ++ ["se"]) 1 = none := by
    unfold checkFijianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["se"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["se"])[(xs ++ ["se"]).length - 1] = "se" := by
      simp [List.getElem_append_right]
    have hnv : "se" ∉ fijianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkFijianNegatorAt (xs ++ ["se"]) d = none := by
    intro d hd
    unfold checkFijianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["se"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["se"])[(xs ++ ["se"]).length - d] =
                  xs[(xs ++ ["se"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["se"]).length - d] ∉ fijianNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [fijianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem fijian_negation_examples :
    fijianNegatorInClause ["gone", "se"] = none ∧
    fijianNegatorInClause ["gone", "sega"] = some "sega" := by
  decide

end ToxRules.Fiji
