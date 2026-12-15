import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Armenian Clinical Emergency Toxicology Rules (`AM` — Ambulance `103` / `911` & `112`)

Formalizes emergency routing (`103` / `911` / `112`) and **Armenian (`hy`) Clause-Bounded
Negation Safety (`der` = *դեռ* "still")** — 42nd language!
-/

namespace ToxRules.Armenia

open ToxRules.Routing

theorem am_routing_103_invariants :
    directoryAM.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryAM) ∧
    "911" ∈ allowedNumberDigits (some directoryAM) := by
  decide

def armenianNegators : List String :=
  [ "voch", "che", "erbeq", "vochinch", "aranc", "chka" ]

def checkArmenianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ armenianNegators then some token else none
  else none

def armenianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkArmenianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkArmenianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkArmenianNegatorAt prefixTokens 3

/-- Safety theorem (42nd language): Armenian `"der"` (*դեռ* = "still") NEVER negates. -/
theorem armenian_der_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ armenianNegators) :
    armenianNegatorInClause (xs ++ ["der"]) = none := by
  have h1 : checkArmenianNegatorAt (xs ++ ["der"]) 1 = none := by
    unfold checkArmenianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["der"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["der"])[(xs ++ ["der"]).length - 1] = "der" := by
      simp [List.getElem_append_right]
    have hnv : "der" ∉ armenianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkArmenianNegatorAt (xs ++ ["der"]) d = none := by
    intro d hd
    unfold checkArmenianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["der"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["der"])[(xs ++ ["der"]).length - d] = xs[(xs ++ ["der"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["der"]).length - d] ∉ armenianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [armenianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem armenian_negation_examples :
    armenianNegatorInClause ["na", "der"] = none ∧
    armenianNegatorInClause ["na", "che"] = some "che" := by
  decide

end ToxRules.Armenia
