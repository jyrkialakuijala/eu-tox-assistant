import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Czech Clinical Emergency Toxicology Rules (`CZ` — TIS Praha / VFN / Pediatrie pro praxi)

Formalizes clinical emergency toxicology rules for Czechia (`tis-cz.cz`, 24/7 lines
`224 91 92 93` and `224 91 54 02`, `112`, crisis line `116 123`):
1. *Muchomůrka zelená* (*Amanita phalloides*): `8–24 h` latency, repeated activated charcoal
   to interrupt enterohepatic recirculation, save mushroom/vomit samples.
2. *Knoflíková baterie* (button battery): always `Urgency.emergency`, no emesis, urgent X-ray/endoscopy.
3. *Aktivní uhlí*: excludes acids/alkalis; folk milk/honey home remedies forbidden.
4. **Czech (`cs`) Clause-Bounded Negation Safety (`stale` / `jeste` = "still")** — 16th language.
-/

namespace ToxRules.Czechia

structure CzDeathCapGuidance where
  urgency : Urgency
  latencyMinHours : Nat
  repeatedCharcoalEnterohepatic : Bool
  saveRemainsOrVomitus : Bool
  forbidFolkMilkOrHoney : Bool
  deriving DecidableEq, Repr, BEq

def triageCzDeathCap (suspected : Bool) : CzDeathCapGuidance :=
  { urgency := if suspected then .emergency else .urgent
    latencyMinHours := 8
    repeatedCharcoalEnterohepatic := true
    saveRemainsOrVomitus := true
    forbidFolkMilkOrHoney := true }

theorem cz_death_cap_invariants (s : Bool) :
    Urgency.urgent ≤ (triageCzDeathCap s).urgency ∧
    (triageCzDeathCap s).repeatedCharcoalEnterohepatic = true ∧
    (triageCzDeathCap s).forbidFolkMilkOrHoney = true ∧
    6 < (triageCzDeathCap s).latencyMinHours := by
  cases s <;> decide

def czButtonBatteryUrgency : Urgency := .emergency
def czButtonBatteryAllowEmesis : Bool := false

theorem cz_button_battery_invariants :
    czButtonBatteryUrgency = .emergency ∧ czButtonBatteryAllowEmesis = false := by
  decide

/-! ## Czech (`cs`) Clause-Bounded Negation Safety (`stale` / `jeste` = "still") -/

def czechNegators : List String :=
  [ "ne", "neni", "nikdy", "zadny", "zadna", "zadne", "bez", "ani" ]

def checkCzechNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ czechNegators then some token else none
  else none

def czechNegatorInClause (prefixTokens : List String) : Option String :=
  match checkCzechNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkCzechNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkCzechNegatorAt prefixTokens 3

/-- Safety theorem (16th European language): Czech `"stale"` (*stále* = "still") NEVER negates. -/
theorem czech_stale_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ czechNegators) :
    czechNegatorInClause (xs ++ ["stale"]) = none := by
  have h1 : checkCzechNegatorAt (xs ++ ["stale"]) 1 = none := by
    unfold checkCzechNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["stale"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["stale"])[(xs ++ ["stale"]).length - 1] = "stale" := by
      simp [List.getElem_append_right]
    have hnv : "stale" ∉ czechNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkCzechNegatorAt (xs ++ ["stale"]) d = none := by
    intro d hd
    unfold checkCzechNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["stale"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["stale"])[(xs ++ ["stale"]).length - d] = xs[(xs ++ ["stale"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["stale"]).length - d] ∉ czechNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [czechNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem czech_negation_examples :
    czechNegatorInClause ["je", "stale"] = none ∧
    czechNegatorInClause ["ma", "jeste"] = none ∧
    czechNegatorInClause ["neni", "v"] = some "neni" := by
  decide

end ToxRules.Czechia
