import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Zimbabwean Clinical Emergency Toxicology Rules (`ZW` — Ambulance `994` / DaTIS Parirenyatwa)

Formalizes clinical emergency toxicology routing for Zimbabwe (`994` / `999`, WHO-recognized
DaTIS Parirenyatwa Hospital Harare) + **Shona (`sn`) `"achiri"` ("still") negation safety** — 37th language!
-/

namespace ToxRules.Zimbabwe

open ToxRules.Routing

theorem zw_routing_994_invariants :
    directoryZW.medicalEmergencyNumber = "994" ∧
    "994" ∈ allowedNumberDigits (some directoryZW) ∧
    "999" ∈ allowedNumberDigits (some directoryZW) := by
  decide

/-! ## Shona (`sn`) Clause-Bounded Negation Safety (`achiri` = "still") -/

def shonaNegators : List String :=
  [ "kwete", "aiwa", "haasi", "hapana", "pasina", "hameno" ]

def checkShonaNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ shonaNegators then some token else none
  else none

def shonaNegatorInClause (prefixTokens : List String) : Option String :=
  match checkShonaNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkShonaNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkShonaNegatorAt prefixTokens 3

/-- Safety theorem (37th language): Shona `"achiri"` ("still") NEVER negates a red flag. -/
theorem shona_achiri_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ shonaNegators) :
    shonaNegatorInClause (xs ++ ["achiri"]) = none := by
  have h1 : checkShonaNegatorAt (xs ++ ["achiri"]) 1 = none := by
    unfold checkShonaNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["achiri"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["achiri"])[(xs ++ ["achiri"]).length - 1] = "achiri" := by
      simp [List.getElem_append_right]
    have hnv : "achiri" ∉ shonaNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkShonaNegatorAt (xs ++ ["achiri"]) d = none := by
    intro d hd
    unfold checkShonaNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["achiri"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["achiri"])[(xs ++ ["achiri"]).length - d] = xs[(xs ++ ["achiri"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["achiri"]).length - d] ∉ shonaNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [shonaNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem shona_negation_examples :
    shonaNegatorInClause ["mwana", "achiri"] = none ∧
    shonaNegatorInClause ["mwana", "haasi"] = some "haasi" := by
  decide

end ToxRules.Zimbabwe
