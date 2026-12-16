import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Uzbek Clinical Emergency Toxicology Rules (`UZ` — WHO/Europe: Ambulance `103` / `112`)

Formalizes clinical emergency routing for Uzbekistan (`103` / `112`, WHO European Region) and
**Uzbek (`uz`) Clause-Bounded Negation Safety (`hali` = "still")** — 61st language!
-/

namespace ToxRules.Uzbekistan

open ToxRules.Routing

theorem uz_routing_103_invariants :
    directoryUZ.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryUZ) ∧
    "112" ∈ allowedNumberDigits (some directoryUZ) := by
  decide

/-! ## Uzbek (`uz`) Clause-Bounded Negation Safety (`hali` = "still") -/

def uzbekNegators : List String :=
  [ "yoq", "emas", "hech", "siz", "yo'q", "bemas" ]

def checkUzbekNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ uzbekNegators then some token else none
  else none

def uzbekNegatorInClause (prefixTokens : List String) : Option String :=
  match checkUzbekNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkUzbekNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkUzbekNegatorAt prefixTokens 3

/-- Safety theorem (61st language): Affirmative Uzbek `"hali"` ("still") NEVER negates. -/
theorem uzbek_hali_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ uzbekNegators) :
    uzbekNegatorInClause (xs ++ ["hali"]) = none := by
  have h1 : checkUzbekNegatorAt (xs ++ ["hali"]) 1 = none := by
    unfold checkUzbekNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["hali"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["hali"])[(xs ++ ["hali"]).length - 1] = "hali" := by
      simp [List.getElem_append_right]
    have hnv : "hali" ∉ uzbekNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkUzbekNegatorAt (xs ++ ["hali"]) d = none := by
    intro d hd
    unfold checkUzbekNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["hali"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["hali"])[(xs ++ ["hali"]).length - d] =
                  xs[(xs ++ ["hali"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["hali"]).length - d] ∉ uzbekNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [uzbekNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem uzbek_negation_examples :
    uzbekNegatorInClause ["bola", "hali"] = none ∧
    uzbekNegatorInClause ["bola", "emas"] = some "emas" := by
  decide

end ToxRules.Uzbekistan
