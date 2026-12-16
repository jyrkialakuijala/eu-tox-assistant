import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# South Korean Clinical Emergency Toxicology Rules (`KR` — `119` / SeoulPCC `1855-2221`)

Formalizes clinical emergency toxicology rules for South Korea (`119` Ambulance/Fire, excluding
`112` Police; Seoul Poison Control Center `1855-2221` 09:00–17:00 weekdays), paraquat/glufosinate
& *Gloydius* pit-viper invariants, and **Korean (`ko`) Clause-Bounded Negation Safety (`ajik` =
*아직* "still")** — 68th language!
-/

namespace ToxRules.SouthKorea

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem kr_routing_and_hours_invariants :
    directoryKR.medicalEmergencyNumber = "119" ∧
    "119" ∈ allowedNumberDigits (some directoryKR) ∧
    "18552221" ∈ allowedNumberDigits (some directoryKR) ∧
    "112" ∉ directoryKR.emergencyNumbers ∧
    isLineOpen krSeoulPccLine 540 = some true ∧
    isLineOpen krSeoulPccLine 1020 = some false ∧
    (triageParaquat 94).allowSupplementalOxygen = false := by
  decide

/-! ## Korean (`ko`) Clause-Bounded Negation Safety (`ajik` = *아직* "still") -/

def koreanNegators : List String :=
  [ "ani", "aniyo", "an", "mot", "eopseo", "eopda", "anhda", "mal" ]

def checkKoreanNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ koreanNegators then some token else none
  else none

def koreanNegatorInClause (prefixTokens : List String) : Option String :=
  match checkKoreanNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkKoreanNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkKoreanNegatorAt prefixTokens 3

/-- Safety theorem (68th language): Affirmative Korean `"ajik"` (*아직* = "still") NEVER negates. -/
theorem korean_ajik_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ koreanNegators) :
    koreanNegatorInClause (xs ++ ["ajik"]) = none := by
  have h1 : checkKoreanNegatorAt (xs ++ ["ajik"]) 1 = none := by
    unfold checkKoreanNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ajik"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ajik"])[(xs ++ ["ajik"]).length - 1] = "ajik" := by
      simp [List.getElem_append_right]
    have hnv : "ajik" ∉ koreanNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkKoreanNegatorAt (xs ++ ["ajik"]) d = none := by
    intro d hd
    unfold checkKoreanNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ajik"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ajik"])[(xs ++ ["ajik"]).length - d] =
                  xs[(xs ++ ["ajik"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ajik"]).length - d] ∉ koreanNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [koreanNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem korean_negation_examples :
    koreanNegatorInClause ["aiga", "ajik"] = none ∧
    koreanNegatorInClause ["aiga", "an"] = some "an" := by
  decide

end ToxRules.SouthKorea
