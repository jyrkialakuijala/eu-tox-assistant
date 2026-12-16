import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Greenlandic Clinical Emergency Toxicology Rules (`GL` — Universal Emergency `112`)

Formalizes clinical emergency routing for Greenland (`112`, local health centre / Queen Ingrid's
Hospital Nuuk fallback) and **Greenlandic / Kalaallisut (`kl`) Clause-Bounded Negation Safety
(`suli` = "still")** — 59th language!
-/

namespace ToxRules.Greenland

open ToxRules.Routing

theorem gl_routing_112_invariants :
    directoryGL.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryGL) ∧
    directoryGL.ifNoPublicLine.isSome = true := by
  decide

/-! ## Greenlandic / Kalaallisut (`kl`) Clause-Bounded Negation Safety (`suli` = "still") -/

def greenlandicNegators : List String :=
  [ "naamik", "naagga", "naggat", "naammanngilaq", "peqanngilaq" ]

def checkGreenlandicNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ greenlandicNegators then some token else none
  else none

def greenlandicNegatorInClause (prefixTokens : List String) : Option String :=
  match checkGreenlandicNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkGreenlandicNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkGreenlandicNegatorAt prefixTokens 3

/-- Safety theorem (59th language): Greenlandic `"suli"` ("still") NEVER negates a red flag. -/
theorem greenlandic_suli_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ greenlandicNegators) :
    greenlandicNegatorInClause (xs ++ ["suli"]) = none := by
  have h1 : checkGreenlandicNegatorAt (xs ++ ["suli"]) 1 = none := by
    unfold checkGreenlandicNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["suli"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["suli"])[(xs ++ ["suli"]).length - 1] = "suli" := by
      simp [List.getElem_append_right]
    have hnv : "suli" ∉ greenlandicNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkGreenlandicNegatorAt (xs ++ ["suli"]) d = none := by
    intro d hd
    unfold checkGreenlandicNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["suli"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["suli"])[(xs ++ ["suli"]).length - d] =
                  xs[(xs ++ ["suli"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["suli"]).length - d] ∉ greenlandicNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [greenlandicNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem greenlandic_negation_examples :
    greenlandicNegatorInClause ["meeraq", "suli"] = none ∧
    greenlandicNegatorInClause ["meeraq", "naamik"] = some "naamik" := by
  decide

end ToxRules.Greenland
