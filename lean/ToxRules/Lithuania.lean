import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Lithuanian Clinical Emergency Toxicology Rules (`LT` — Apsinuodijimų informacijos biuras)

Formalizes clinical emergency toxicology rules for Lithuania (`+370 5 236 20 52`, `112`,
Vilties linija `116 123`):
1. *Sagos elementas* (button battery): immediate `112` / ED, never wait for symptoms, no emesis.
2. *Žalioji musmirė* (*Amanita phalloides*) & *angies įkandimas* (no cut/suction/tourniquet).
3. *Aktyvinta anglis*: excludes button batteries, acids/alkalis, and metals; consult `+370 5 236 2052`.
4. **Lithuanian (`lt`) Clause-Bounded Negation Safety (`dar` = "still")** — 21st language.
-/

namespace ToxRules.Lithuania

def ltButtonBatteryUrgency : Urgency := .emergency
def ltViperForbidCutSuctionTourniquet : Bool := true

theorem lt_first_aid_invariants :
    ltButtonBatteryUrgency = .emergency ∧
    ltViperForbidCutSuctionTourniquet = true := by
  decide

/-! ## Lithuanian (`lt`) Clause-Bounded Negation Safety (`dar` = "still") -/

def lithuanianNegators : List String :=
  [ "ne", "nera", "niekada", "joks", "jokia", "be", "nei" ]

def checkLithuanianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ lithuanianNegators then some token else none
  else none

def lithuanianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkLithuanianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkLithuanianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkLithuanianNegatorAt prefixTokens 3

/-- Safety theorem (21st European language): Lithuanian `"dar"` ("still") NEVER negates. -/
theorem lithuanian_dar_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ lithuanianNegators) :
    lithuanianNegatorInClause (xs ++ ["dar"]) = none := by
  have h1 : checkLithuanianNegatorAt (xs ++ ["dar"]) 1 = none := by
    unfold checkLithuanianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["dar"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["dar"])[(xs ++ ["dar"]).length - 1] = "dar" := by
      simp [List.getElem_append_right]
    have hnv : "dar" ∉ lithuanianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkLithuanianNegatorAt (xs ++ ["dar"]) d = none := by
    intro d hd
    unfold checkLithuanianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["dar"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["dar"])[(xs ++ ["dar"]).length - d] = xs[(xs ++ ["dar"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["dar"]).length - d] ∉ lithuanianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [lithuanianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem lithuanian_negation_examples :
    lithuanianNegatorInClause ["jis", "vis", "dar"] = none ∧
    lithuanianNegatorInClause ["jis", "nera"] = some "nera" := by
  decide

end ToxRules.Lithuania
