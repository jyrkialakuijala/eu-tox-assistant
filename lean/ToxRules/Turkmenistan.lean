import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Turkmen Clinical Emergency Toxicology Rules (`TM` — WHO/Europe: Ambulance `103` / `112`)

Formalizes clinical emergency routing for Turkmenistan (`103` / `112`, completing **100% of
all 53 WHO European Region Member States**) and **Turkmen (`tk`) Clause-Bounded Negation
Safety (`heniz` = "still")** — 64th language!
-/

namespace ToxRules.Turkmenistan

open ToxRules.Routing

theorem tm_routing_103_invariants :
    directoryTM.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryTM) ∧
    "112" ∈ allowedNumberDigits (some directoryTM) := by
  decide

/-! ## Turkmen (`tk`) Clause-Bounded Negation Safety (`heniz` = "still") -/

def turkmenNegators : List String :=
  [ "yok", "dal", "hich", "syz", "ýok", "däl" ]

def checkTurkmenNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ turkmenNegators then some token else none
  else none

def turkmenNegatorInClause (prefixTokens : List String) : Option String :=
  match checkTurkmenNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkTurkmenNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkTurkmenNegatorAt prefixTokens 3

/-- Safety theorem (64th language): Affirmative Turkmen `"heniz"` ("still") NEVER negates. -/
theorem turkmen_heniz_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ turkmenNegators) :
    turkmenNegatorInClause (xs ++ ["heniz"]) = none := by
  have h1 : checkTurkmenNegatorAt (xs ++ ["heniz"]) 1 = none := by
    unfold checkTurkmenNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["heniz"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["heniz"])[(xs ++ ["heniz"]).length - 1] = "heniz" := by
      simp [List.getElem_append_right]
    have hnv : "heniz" ∉ turkmenNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkTurkmenNegatorAt (xs ++ ["heniz"]) d = none := by
    intro d hd
    unfold checkTurkmenNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["heniz"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["heniz"])[(xs ++ ["heniz"]).length - d] =
                  xs[(xs ++ ["heniz"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["heniz"]).length - d] ∉ turkmenNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [turkmenNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem turkmen_negation_examples :
    turkmenNegatorInClause ["chaga", "heniz"] = none ∧
    turkmenNegatorInClause ["chaga", "dal"] = some "dal" := by
  decide

end ToxRules.Turkmenistan
