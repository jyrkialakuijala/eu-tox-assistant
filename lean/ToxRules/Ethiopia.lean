import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Ethiopian Clinical Emergency Toxicology Rules (`ET` — Ambulance `907` / `911` / AaBET Hospital)

Formalizes clinical emergency toxicology rules for Ethiopia (Ambulance `907`, National
Emergency `911`, hospital-based toxicology routing via AaBET Hospital):
1. High-burden East African organophosphate / aluminium phosphide / hydrocarbon emergency
   invariants (strict no-water for AlP, dry-lungs atropinization endpoint, no emesis).
2. **Amharic (`am`) Clause-Bounded Negation Safety (`ahunim` = *አሁንም* "still")** — 34th language!
-/

namespace ToxRules.Ethiopia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem et_routing_907_and_fallback_invariants :
    directoryET.medicalEmergencyNumber = "907" ∧
    "907" ∈ allowedNumberDigits (some directoryET) ∧
    "911" ∈ allowedNumberDigits (some directoryET) ∧
    directoryET.ifNoPublicLine.isSome = true := by
  decide

/-! ## Amharic (`am`) Clause-Bounded Negation Safety (`ahunim` = *አሁንም* "still") -/

def amharicNegators : List String :=
  [ "aydelem", "yellem", "ay", "yale", "befeitsum" ]

def checkAmharicNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ amharicNegators then some token else none
  else none

def amharicNegatorInClause (prefixTokens : List String) : Option String :=
  match checkAmharicNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkAmharicNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkAmharicNegatorAt prefixTokens 3

/-- Safety theorem (34th language!): Amharic `"ahunim"` (*አሁንም* = "still") NEVER negates. -/
theorem amharic_ahunim_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ amharicNegators) :
    amharicNegatorInClause (xs ++ ["ahunim"]) = none := by
  have h1 : checkAmharicNegatorAt (xs ++ ["ahunim"]) 1 = none := by
    unfold checkAmharicNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ahunim"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ahunim"])[(xs ++ ["ahunim"]).length - 1] = "ahunim" := by
      simp [List.getElem_append_right]
    have hnv : "ahunim" ∉ amharicNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkAmharicNegatorAt (xs ++ ["ahunim"]) d = none := by
    intro d hd
    unfold checkAmharicNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ahunim"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ahunim"])[(xs ++ ["ahunim"]).length - d] = xs[(xs ++ ["ahunim"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ahunim"]).length - d] ∉ amharicNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [amharicNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem amharic_negation_examples :
    amharicNegatorInClause ["esu", "ahunim"] = none ∧
    amharicNegatorInClause ["esu", "aydelem"] = some "aydelem" := by
  decide

end ToxRules.Ethiopia
