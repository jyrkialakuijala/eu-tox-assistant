import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# North Macedonian Clinical Emergency Toxicology Rules (`MK` — Ambulance `194` / `112`)

Formalizes emergency routing (`194` / `112`) and **Macedonian (`mk`) Clause-Bounded
Negation Safety (`ushte` = *уште* "still")** — 41st language!
-/

namespace ToxRules.NorthMacedonia

open ToxRules.Routing

theorem mk_routing_194_invariants :
    directoryMK.medicalEmergencyNumber = "194" ∧
    "194" ∈ allowedNumberDigits (some directoryMK) ∧
    "112" ∈ allowedNumberDigits (some directoryMK) := by
  decide

def macedonianNegators : List String :=
  [ "ne", "nikogash", "nikoj", "nitu", "bez", "nema" ]

def checkMacedonianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ macedonianNegators then some token else none
  else none

def macedonianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkMacedonianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkMacedonianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkMacedonianNegatorAt prefixTokens 3

/-- Safety theorem (41st language): Macedonian `"ushte"` (*уште* = "still") NEVER negates. -/
theorem macedonian_ushte_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ macedonianNegators) :
    macedonianNegatorInClause (xs ++ ["ushte"]) = none := by
  have h1 : checkMacedonianNegatorAt (xs ++ ["ushte"]) 1 = none := by
    unfold checkMacedonianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ushte"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ushte"])[(xs ++ ["ushte"]).length - 1] = "ushte" := by
      simp [List.getElem_append_right]
    have hnv : "ushte" ∉ macedonianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkMacedonianNegatorAt (xs ++ ["ushte"]) d = none := by
    intro d hd
    unfold checkMacedonianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ushte"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ushte"])[(xs ++ ["ushte"]).length - d] = xs[(xs ++ ["ushte"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ushte"]).length - d] ∉ macedonianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [macedonianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem macedonian_negation_examples :
    macedonianNegatorInClause ["toj", "ushte", "e"] = none ∧
    macedonianNegatorInClause ["toj", "ne", "e"] = some "ne" := by
  decide

end ToxRules.NorthMacedonia
