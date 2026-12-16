import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Australia

/-!
# Papua New Guinea Clinical Emergency Toxicology Rules (`PG` — St John `111`)

Formalizes clinical emergency routing for Papua New Guinea (St John Ambulance `111`),
**Papuan Taipan (*Oxyuranus scutellatus canni*)** mandatory ANZCOR-style Pressure
Immobilisation Technique (PIT), and **Tok Pisin (`tpi`) Clause-Bounded Negation Safety
(`yet` = "still")** — 82nd language!
-/

namespace ToxRules.PapuaNewGuinea

open ToxRules.Routing
open ToxRules.Australia

theorem pg_routing_111_and_taipan_pit_invariants :
    directoryPG.medicalEmergencyNumber = "111" ∧
    "111" ∈ allowedNumberDigits (some directoryPG) ∧
    (triageAuBite .australianSnake).usePressureImmobilisation = true ∧
    (triageAuBite .australianSnake).forbidWashCutSuckTourniquet = true := by
  decide

/-! ## Tok Pisin (`tpi`) Clause-Bounded Negation Safety (`yet` = "still") -/

def tokPisinNegators : List String :=
  [ "nogat", "no", "noken", "maski", "ino" ]

def checkTokPisinNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ tokPisinNegators then some token else none
  else none

def tokPisinNegatorInClause (prefixTokens : List String) : Option String :=
  match checkTokPisinNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkTokPisinNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkTokPisinNegatorAt prefixTokens 3

/-- Safety theorem (82nd language): Affirmative Tok Pisin `"yet"` ("still") NEVER negates. -/
theorem tok_pisin_yet_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ tokPisinNegators) :
    tokPisinNegatorInClause (xs ++ ["yet"]) = none := by
  have h1 : checkTokPisinNegatorAt (xs ++ ["yet"]) 1 = none := by
    unfold checkTokPisinNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["yet"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["yet"])[(xs ++ ["yet"]).length - 1] = "yet" := by
      simp [List.getElem_append_right]
    have hnv : "yet" ∉ tokPisinNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkTokPisinNegatorAt (xs ++ ["yet"]) d = none := by
    intro d hd
    unfold checkTokPisinNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["yet"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["yet"])[(xs ++ ["yet"]).length - d] =
                  xs[(xs ++ ["yet"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["yet"]).length - d] ∉ tokPisinNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [tokPisinNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem tok_pisin_negation_examples :
    tokPisinNegatorInClause ["pikinini", "stap", "yet"] = none ∧
    tokPisinNegatorInClause ["pikinini", "no"] = some "no" := by
  decide

end ToxRules.PapuaNewGuinea
