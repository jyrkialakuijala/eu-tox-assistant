import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Liswati Clinical Emergency Toxicology Rules (`SZ` — EMS Ambulance `977` / `999`)

Formalizes clinical emergency routing for Eswatini (EMS Ambulance `977` / `999`) and
**siSwati (`ss`) Clause-Bounded Negation Safety (`solo` = "still")** — 56th language!
-/

namespace ToxRules.Eswatini

open ToxRules.Routing

theorem sz_routing_977_invariants :
    directorySZ.medicalEmergencyNumber = "977" ∧
    "977" ∈ allowedNumberDigits (some directorySZ) ∧
    "999" ∈ allowedNumberDigits (some directorySZ) := by
  decide

/-! ## siSwati (`ss`) Clause-Bounded Negation Safety (`solo` = "still") -/

def siswatiNegators : List String :=
  [ "cha", "akukho", "hhayi", "ngaphandle", "angeke" ]

def checkSiswatiNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ siswatiNegators then some token else none
  else none

def siswatiNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSiswatiNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSiswatiNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSiswatiNegatorAt prefixTokens 3

/-- Safety theorem (56th language): siSwati `"solo"` ("still") NEVER negates a red flag. -/
theorem siswati_solo_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ siswatiNegators) :
    siswatiNegatorInClause (xs ++ ["solo"]) = none := by
  have h1 : checkSiswatiNegatorAt (xs ++ ["solo"]) 1 = none := by
    unfold checkSiswatiNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["solo"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["solo"])[(xs ++ ["solo"]).length - 1] = "solo" := by
      simp [List.getElem_append_right]
    have hnv : "solo" ∉ siswatiNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSiswatiNegatorAt (xs ++ ["solo"]) d = none := by
    intro d hd
    unfold checkSiswatiNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["solo"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["solo"])[(xs ++ ["solo"]).length - d] =
                  xs[(xs ++ ["solo"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["solo"]).length - d] ∉ siswatiNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [siswatiNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem siswati_negation_examples :
    siswatiNegatorInClause ["umntfwana", "solo"] = none ∧
    siswatiNegatorInClause ["umntfwana", "cha"] = some "cha" := by
  decide

end ToxRules.Eswatini
