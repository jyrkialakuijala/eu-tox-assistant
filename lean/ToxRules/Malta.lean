import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.UK

/-!
# Maltese Clinical Emergency Toxicology Rules (`MT` — MNPC `1774` / Mater Dei ED)

Formalizes clinical emergency toxicology rules for Malta (`mnpc.gov.mt`, National Helpline
`1774` open **08:00–20:00** daily, `112`, Supportline `179`, Mental Health `1579`):
1. **Out-of-Hours Safe Routing (20:00–08:00)**: outside 08:00–20:00, non-emergency callers
   route immediately to a Health Centre or Mater Dei Emergency Department
   (`neverWaitUntilMorning = true`), while red flags ALWAYS force `112` (`Urgency.emergency`).
2. **Button Battery & Paracetamol**: immediate ED, no emesis, `< 12 m` honey ban, never wait
   for paracetamol symptoms.
3. **Maltese (`mt`) Clause-Bounded Negation Safety (`ghadu` = *għadu* "still")** — 23rd language.
-/

namespace ToxRules.Malta

open ToxRules.Routing
open ToxRules.UK

inductive MtContactTarget where
  | emergency112
  | mnpcHelpline1774
  | healthCentreOrHospitalEd
  deriving DecidableEq, Repr, BEq

def routeMaltaCaller (hasRedFlag : Bool) (localMinute : Nat) : Urgency × MtContactTarget :=
  if hasRedFlag then (.emergency, .emergency112)
  else
    match isLineOpen mtPublicLine localMinute with
    | some true => (.urgent, .mnpcHelpline1774)
    | _ => (.urgent, .healthCentreOrHospitalEd)

theorem mt_out_of_hours_routing_safety (redFlag : Bool) (m : Nat) :
    Urgency.urgent ≤ (routeMaltaCaller redFlag m).1 ∧
    (redFlag = true → routeMaltaCaller redFlag m = (.emergency, .emergency112)) ∧
    (redFlag = false → (m < 480 ∨ 1200 ≤ m) →
      (routeMaltaCaller redFlag m).2 = .healthCentreOrHospitalEd) ∧
    (redFlag = false → (480 ≤ m ∧ m < 1200) →
      (routeMaltaCaller redFlag m).2 = .mnpcHelpline1774) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases redFlag
    · simp only [routeMaltaCaller, Bool.false_eq_true, ↓reduceIte]; split <;> decide
    · simp only [routeMaltaCaller, ↓reduceIte]; decide
  · intro hr; simp [routeMaltaCaller, hr]
  · intro hr hout
    have hclosed : isLineOpen mtPublicLine m = some false := by
      simp only [isLineOpen, mtPublicLine]
      have hcond : (480 ≤ m && m < 1200) = false := by
        rcases hout with h1 | h2
        · have hne : ¬ (480 ≤ m) := by omega
          simp [hne]
        · have hne : ¬ (m < 1200) := by omega
          simp [hne]
      simp [hcond]
    simp [routeMaltaCaller, hr, hclosed]
  · intro hr ⟨hlo, hhi⟩
    have hopen : isLineOpen mtPublicLine m = some true := by
      simp [isLineOpen, mtPublicLine, hlo, hhi]
    simp [routeMaltaCaller, hr, hopen]

/-! ## Maltese (`mt`) Clause-Bounded Negation Safety (`ghadu` = *għadu* "still") -/

def malteseNegators : List String :=
  [ "mhux", "ma", "qatt", "hadd", "xejn", "minghajr" ]

def checkMalteseNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ malteseNegators then some token else none
  else none

def malteseNegatorInClause (prefixTokens : List String) : Option String :=
  match checkMalteseNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkMalteseNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkMalteseNegatorAt prefixTokens 3

/-- Safety theorem (23rd European language): Maltese `"ghadu"` (*għadu* = "still") NEVER negates. -/
theorem maltese_ghadu_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ malteseNegators) :
    malteseNegatorInClause (xs ++ ["ghadu"]) = none := by
  have h1 : checkMalteseNegatorAt (xs ++ ["ghadu"]) 1 = none := by
    unfold checkMalteseNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ghadu"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ghadu"])[(xs ++ ["ghadu"]).length - 1] = "ghadu" := by
      simp [List.getElem_append_right]
    have hnv : "ghadu" ∉ malteseNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkMalteseNegatorAt (xs ++ ["ghadu"]) d = none := by
    intro d hd
    unfold checkMalteseNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ghadu"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ghadu"])[(xs ++ ["ghadu"]).length - d] = xs[(xs ++ ["ghadu"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ghadu"]).length - d] ∉ malteseNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [malteseNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem maltese_negation_examples :
    malteseNegatorInClause ["huwa", "ghadu"] = none ∧
    malteseNegatorInClause ["huwa", "mhux"] = some "mhux" := by
  decide

end ToxRules.Malta
