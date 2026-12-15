import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Burundian Clinical Emergency Toxicology Rules (`BI` — `112` / Red Cross `109`)

Formalizes clinical emergency routing for Burundi (`112` / Red Cross `109`) and
**Kirundi (`rn`) Clause-Bounded Negation Safety (`aracari` = "still")** — 54th language!
-/

namespace ToxRules.Burundi

open ToxRules.Routing

theorem bi_routing_112_invariants :
    directoryBI.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryBI) ∧
    "109" ∈ allowedNumberDigits (some directoryBI) := by
  decide

/-! ## Kirundi (`rn`) Clause-Bounded Negation Safety (`aracari` = "still") -/

def kirundiNegators : List String :=
  [ "oya", "nta", "si", "ntari", "ntawe", "ntaco" ]

def checkKirundiNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ kirundiNegators then some token else none
  else none

def kirundiNegatorInClause (prefixTokens : List String) : Option String :=
  match checkKirundiNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkKirundiNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkKirundiNegatorAt prefixTokens 3

/-- Safety theorem (54th language): Kirundi `"aracari"` ("still") NEVER negates a red flag. -/
theorem kirundi_aracari_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ kirundiNegators) :
    kirundiNegatorInClause (xs ++ ["aracari"]) = none := by
  have h1 : checkKirundiNegatorAt (xs ++ ["aracari"]) 1 = none := by
    unfold checkKirundiNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["aracari"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["aracari"])[(xs ++ ["aracari"]).length - 1] = "aracari" := by
      simp [List.getElem_append_right]
    have hnv : "aracari" ∉ kirundiNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkKirundiNegatorAt (xs ++ ["aracari"]) d = none := by
    intro d hd
    unfold checkKirundiNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["aracari"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["aracari"])[(xs ++ ["aracari"]).length - d] =
                  xs[(xs ++ ["aracari"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["aracari"]).length - d] ∉ kirundiNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [kirundiNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem kirundi_negation_examples :
    kirundiNegatorInClause ["umwana", "aracari"] = none ∧
    kirundiNegatorInClause ["umwana", "ntari"] = some "ntari" := by
  decide

end ToxRules.Burundi
