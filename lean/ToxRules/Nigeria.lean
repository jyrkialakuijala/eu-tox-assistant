import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Nigerian Clinical Emergency Toxicology Rules (`NG` — NCC/NEMSAS `112` / NAFDAC)

Formalizes clinical emergency toxicology rules for Nigeria (Unified Emergency `112`,
NAFDAC fallback `0700 162 3322`):
1. High-burden West African *Echis ocellatus* (carpet/saw-scaled viper — 20WBCT antivenom
   trigger!), paraffin/kerosene paediatric ingestion, and organophosphate pesticide protocols.
2. **Hausa (`ha`) Clause-Bounded Negation Safety (`har` / `har yanzu` = "still")** — 33rd language!
-/

namespace ToxRules.Nigeria

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ng_routing_and_west_african_echis_invariants :
    directoryNG.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryNG) ∧
    "07001623322" ∈ allowedNumberDigits (some directoryNG) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic, wbct20Clotted := some false,
        descendingCranialPalsy := false, severeLocalOrSystemic := false }).systemicAntivenomIndicated = true := by
  decide

/-! ## Hausa (`ha`) Clause-Bounded Negation Safety (`yanzu` / `har` = "still") -/

def hausaNegators : List String :=
  [ "ba", "baa", "babu", "kada", "kar", "taba" ]

def checkHausaNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ hausaNegators then some token else none
  else none

def hausaNegatorInClause (prefixTokens : List String) : Option String :=
  match checkHausaNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkHausaNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkHausaNegatorAt prefixTokens 3

/-- Safety theorem (33rd language): Hausa `"yanzu"` (*har yanzu* = "still") NEVER negates. -/
theorem hausa_har_yanzu_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ hausaNegators) :
    hausaNegatorInClause (xs ++ ["har", "yanzu"]) = none := by
  have h1 : checkHausaNegatorAt (xs ++ ["har", "yanzu"]) 1 = none := by
    unfold checkHausaNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["har", "yanzu"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["har", "yanzu"])[(xs ++ ["har", "yanzu"]).length - 1] = "yanzu" := by
      simp [List.getElem_append_right]
    have hnv : "yanzu" ∉ hausaNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have h2 : checkHausaNegatorAt (xs ++ ["har", "yanzu"]) 2 = none := by
    unfold checkHausaNegatorAt
    have hlen : 2 ≥ 1 ∧ 2 ≤ (xs ++ ["har", "yanzu"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["har", "yanzu"])[(xs ++ ["har", "yanzu"]).length - 2] = "har" := by
      simp [List.getElem_append_right]
    have hnv : "har" ∉ hausaNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have h3 : checkHausaNegatorAt (xs ++ ["har", "yanzu"]) 3 = none := by
    unfold checkHausaNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["har", "yanzu"]).length - 3 < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["har", "yanzu"])[(xs ++ ["har", "yanzu"]).length - 3] =
                  xs[(xs ++ ["har", "yanzu"]).length - 3] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["har", "yanzu"]).length - 3] ∉ hausaNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [hausaNegatorInClause, h1, h2, h3]

theorem hausa_negation_examples :
    hausaNegatorInClause ["yana", "har", "yanzu"] = none ∧
    hausaNegatorInClause ["ba", "shi"] = some "ba" := by
  decide

end ToxRules.Nigeria
