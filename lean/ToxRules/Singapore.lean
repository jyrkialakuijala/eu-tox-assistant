import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.HongKong

/-!
# Singaporean Clinical Emergency Toxicology Rules (`SG` — SCDF `995`, NO `999` Police!)

Formalizes clinical emergency toxicology routing for Singapore (SCDF Ambulance & Fire `995`,
explicitly excluding `999` Police via `sg_995_ambulance_while_999_is_police`), herbal aconite
safety, and **Malay / Bahasa Melayu (`ms`) Clause-Bounded Negation Safety (`masih` = "still")**
— 75th language!
-/

namespace ToxRules.Singapore

open ToxRules.Routing
open ToxRules.HongKong

theorem sg_routing_995_and_aconite_invariants :
    directorySG.medicalEmergencyNumber = "995" ∧
    "995" ∈ allowedNumberDigits (some directorySG) ∧
    "999" ∉ allowedNumberDigits (some directorySG) ∧
    triageAconiteHerbal.continuousEcgAndDefibReadiness = true := by
  decide

/-! ## Malay / Indonesian (`ms`/`id`) Clause-Bounded Negation Safety (`masih` = "still") -/

def malayNegators : List String :=
  [ "tidak", "tak", "bukan", "belum", "jangan", "tanpa", "tiada" ]

def checkMalayNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ malayNegators then some token else none
  else none

def malayNegatorInClause (prefixTokens : List String) : Option String :=
  match checkMalayNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkMalayNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkMalayNegatorAt prefixTokens 3

/-- Safety theorem (75th language): Affirmative Malay/Indonesian `"masih"` ("still") NEVER negates. -/
theorem malay_masih_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ malayNegators) :
    malayNegatorInClause (xs ++ ["masih"]) = none := by
  have h1 : checkMalayNegatorAt (xs ++ ["masih"]) 1 = none := by
    unfold checkMalayNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["masih"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["masih"])[(xs ++ ["masih"]).length - 1] = "masih" := by
      simp [List.getElem_append_right]
    have hnv : "masih" ∉ malayNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkMalayNegatorAt (xs ++ ["masih"]) d = none := by
    intro d hd
    unfold checkMalayNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["masih"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["masih"])[(xs ++ ["masih"]).length - d] =
                  xs[(xs ++ ["masih"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["masih"]).length - d] ∉ malayNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [malayNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem malay_negation_examples :
    malayNegatorInClause ["anak", "masih"] = none ∧
    malayNegatorInClause ["anak", "tidak"] = some "tidak" := by
  decide

end ToxRules.Singapore
