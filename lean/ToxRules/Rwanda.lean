import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Rwandan Clinical Emergency Toxicology Rules (`RW` — SAMU `912` / `112`)

Formalizes clinical emergency toxicology routing for Rwanda (SAMU Ambulance `912` / General `112`),
East African clinical toxicology invariants, and **Kinyarwanda (`rw`) Clause-Bounded Negation
Safety (`aracyari` = "still")** — 45th language!
-/

namespace ToxRules.Rwanda

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem rw_routing_912_invariants :
    directoryRW.medicalEmergencyNumber = "912" ∧
    "912" ∈ allowedNumberDigits (some directoryRW) ∧
    "112" ∈ allowedNumberDigits (some directoryRW) ∧
    directoryRW.ifNoPublicLine.isSome = true := by
  decide

/-! ## Kinyarwanda (`rw`) Clause-Bounded Negation Safety (`aracyari` = "still") -/

def kinyarwandaNegators : List String :=
  [ "oya", "nta", "si", "ntari", "ntawe", "ntacyo" ]

def checkKinyarwandaNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ kinyarwandaNegators then some token else none
  else none

def kinyarwandaNegatorInClause (prefixTokens : List String) : Option String :=
  match checkKinyarwandaNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkKinyarwandaNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkKinyarwandaNegatorAt prefixTokens 3

/-- Safety theorem (45th language): Kinyarwanda `"aracyari"` ("still") NEVER negates a red flag. -/
theorem kinyarwanda_aracyari_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ kinyarwandaNegators) :
    kinyarwandaNegatorInClause (xs ++ ["aracyari"]) = none := by
  have h1 : checkKinyarwandaNegatorAt (xs ++ ["aracyari"]) 1 = none := by
    unfold checkKinyarwandaNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["aracyari"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["aracyari"])[(xs ++ ["aracyari"]).length - 1] = "aracyari" := by
      simp [List.getElem_append_right]
    have hnv : "aracyari" ∉ kinyarwandaNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkKinyarwandaNegatorAt (xs ++ ["aracyari"]) d = none := by
    intro d hd
    unfold checkKinyarwandaNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["aracyari"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["aracyari"])[(xs ++ ["aracyari"]).length - d] =
                  xs[(xs ++ ["aracyari"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["aracyari"]).length - d] ∉ kinyarwandaNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [kinyarwandaNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem kinyarwanda_negation_examples :
    kinyarwandaNegatorInClause ["umwana", "aracyari"] = none ∧
    kinyarwandaNegatorInClause ["umwana", "ntari"] = some "ntari" := by
  decide

end ToxRules.Rwanda
