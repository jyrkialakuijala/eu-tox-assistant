import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Kyrgyz Clinical Emergency Toxicology Rules (`KG` — WHO/Europe: Ambulance `103` / `112`)

Formalizes clinical emergency routing for Kyrgyzstan (`103` / `112`, WHO European Region) and
**Kyrgyz (`ky`) Clause-Bounded Negation Safety (`dagy` = *дагы* "still")** — 62nd language!
-/

namespace ToxRules.Kyrgyzstan

open ToxRules.Routing

theorem kg_routing_103_invariants :
    directoryKG.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryKG) ∧
    "112" ∈ allowedNumberDigits (some directoryKG) := by
  decide

/-! ## Kyrgyz (`ky`) Clause-Bounded Negation Safety (`dagy` = *дагы* "still") -/

def kyrgyzNegators : List String :=
  [ "jok", "emes", "ech", "syz", "zhoq" ]

def checkKyrgyzNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ kyrgyzNegators then some token else none
  else none

def kyrgyzNegatorInClause (prefixTokens : List String) : Option String :=
  match checkKyrgyzNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkKyrgyzNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkKyrgyzNegatorAt prefixTokens 3

/-- Safety theorem (62nd language): Affirmative Kyrgyz `"dagy"` (*дагы* = "still") NEVER negates. -/
theorem kyrgyz_dagy_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ kyrgyzNegators) :
    kyrgyzNegatorInClause (xs ++ ["dagy"]) = none := by
  have h1 : checkKyrgyzNegatorAt (xs ++ ["dagy"]) 1 = none := by
    unfold checkKyrgyzNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["dagy"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["dagy"])[(xs ++ ["dagy"]).length - 1] = "dagy" := by
      simp [List.getElem_append_right]
    have hnv : "dagy" ∉ kyrgyzNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkKyrgyzNegatorAt (xs ++ ["dagy"]) d = none := by
    intro d hd
    unfold checkKyrgyzNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["dagy"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["dagy"])[(xs ++ ["dagy"]).length - d] =
                  xs[(xs ++ ["dagy"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["dagy"]).length - d] ∉ kyrgyzNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [kyrgyzNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem kyrgyz_negation_examples :
    kyrgyzNegatorInClause ["bala", "dagy"] = none ∧
    kyrgyzNegatorInClause ["bala", "emes"] = some "emes" := by
  decide

end ToxRules.Kyrgyzstan
