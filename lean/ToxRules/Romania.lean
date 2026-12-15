import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Romanian Clinical Emergency Toxicology Rules (`RO` — TOXAPEL Grigore Alexandrescu)

Formalizes clinical emergency toxicology rules for Romania (`TOXAPEL 021 210 6282`, `112`,
Antisuicid `0800 801 200`):
1. *Baterie tip nasture* (button battery): immediate `112` / paediatric surgery, NO emesis,
   NO food or drink.
2. *Mușcătură de viperă*: immobilize below heart, NO cut/suction/tourniquet/direct ice.
3. *Ciuperci* (wild mushrooms): `6–24 h` latency, NO milk/alcohol, NEVER induce vomiting
   in drowsy or unconscious victims (`ro_emesis_banned_if_impaired`).
4. **Romanian (`ro`) Clause-Bounded Negation Safety (`inca` = *încă* "still")** — 26th language.
-/

namespace ToxRules.Romania

def roEmesisAllowedForMushroom (fullyConscious : Bool) (toxapelOr112Approved : Bool) : Bool :=
  fullyConscious && toxapelOr112Approved

theorem ro_emesis_banned_if_impaired_or_unapproved (c a : Bool) :
    (c = false → roEmesisAllowedForMushroom c a = false) ∧
    (a = false → roEmesisAllowedForMushroom c a = false) := by
  cases c <;> cases a <;> decide

def roViperForbidCutSuctionTourniquetIce : Bool := true
def roButtonBatteryUrgency : Urgency := .emergency

theorem ro_first_aid_invariants :
    roViperForbidCutSuctionTourniquetIce = true ∧
    roButtonBatteryUrgency = .emergency := by
  decide

/-! ## Romanian (`ro`) Clause-Bounded Negation Safety (`inca` = *încă* "still") -/

def romanianNegators : List String :=
  [ "nu", "niciodata", "niciun", "nicio", "fara", "nici" ]

def checkRomanianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ romanianNegators then some token else none
  else none

def romanianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkRomanianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkRomanianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkRomanianNegatorAt prefixTokens 3

/-- Safety theorem (26th European language): Romanian `"inca"` (*încă* = "still") NEVER negates. -/
theorem romanian_inca_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ romanianNegators) :
    romanianNegatorInClause (xs ++ ["inca"]) = none := by
  have h1 : checkRomanianNegatorAt (xs ++ ["inca"]) 1 = none := by
    unfold checkRomanianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["inca"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["inca"])[(xs ++ ["inca"]).length - 1] = "inca" := by
      simp [List.getElem_append_right]
    have hnv : "inca" ∉ romanianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkRomanianNegatorAt (xs ++ ["inca"]) d = none := by
    intro d hd
    unfold checkRomanianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["inca"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["inca"])[(xs ++ ["inca"]).length - d] = xs[(xs ++ ["inca"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["inca"]).length - d] ∉ romanianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [romanianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem romanian_negation_examples :
    romanianNegatorInClause ["el", "este", "inca"] = none ∧
    romanianNegatorInClause ["el", "nu", "este"] = some "nu" := by
  decide

end ToxRules.Romania
