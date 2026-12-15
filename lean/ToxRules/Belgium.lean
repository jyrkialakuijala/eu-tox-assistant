import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.DoseAssessment
import ToxRules.UK

/-!
# Belgian Clinical Emergency Toxicology Rules (`BE` — Centre Antipoisons / Antigifcentrum)

Formalizes clinical emergency toxicology rules for Belgium, sourced from:
- **Centre Antipoisons / Antigifcentrum** (`centreantipoisons.be`, `poisoncentre.be` —
  free 24/7 national number `070 245 245`), **`112`**, and Belgium's 5 trilingual
  verified crisis lines (`106`, `107`, `108`, `1813`, `0800 32 123`).

Modules formalized:
1. **Button Battery (*knoopcelbatterij / pile bouton*)**: always `Urgency.emergency`
   (`2 h` oesophageal burn window, no emesis, honey `10 mL × 6` ONLY if `≥ 12 m` and `< 12 h`).
2. **Mushroom Latency Stratification (*paddenstoelen / champignons*)**: early (`≤ 2 h`) vs.
   delayed (`≥ 6 h`, *Amanita phalloides* high lethality → `Urgency.emergency`).
3. **Activated Charcoal (*actieve kool / charbon actif*)**: optimal `≤ 60 min`, excludes
   acids/bases, alcohols, heavy metals, hydrocarbons, and lithium.
4. **Dutch (`nl`) Clause-Bounded Negation Safety (`nog` = "still")** — 13th European language.
-/

namespace ToxRules.Belgium

open ToxRules.UK

structure BeButtonBatteryGuidance where
  urgency : Urgency
  esophagealBurnWindowHours : Nat
  forbidEmesis : Bool
  allowHoneyEnRoute : Bool
  honeyMaxTotalMl : Nat
  delayEdForHoney : Bool
  deriving DecidableEq, Repr, BEq

def triageBeButtonBattery (inp : UkButtonBatteryInput) : BeButtonBatteryGuidance :=
  let ok := decide (12 ≤ inp.ageMonths) && decide (inp.timeSinceIngestionHours < 12) &&
            inp.fullyConsciousAbleToSwallowNoAirwayDistress && inp.honeyImmediatelyAvailable
  { urgency := .emergency
    esophagealBurnWindowHours := 2
    forbidEmesis := true
    allowHoneyEnRoute := ok
    honeyMaxTotalMl := if ok then 60 else 0
    delayEdForHoney := false }

theorem be_button_battery_infant_safe (inp : UkButtonBatteryInput) (h : inp.ageMonths < 12) :
    (triageBeButtonBattery inp).urgency = .emergency ∧
    (triageBeButtonBattery inp).forbidEmesis = true ∧
    (triageBeButtonBattery inp).delayEdForHoney = false ∧
    (triageBeButtonBattery inp).allowHoneyEnRoute = false := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  exact ⟨rfl, rfl, rfl, by simp [triageBeButtonBattery, hnot]⟩

inductive BeMushroomLatencyBand where
  | earlyWithin2h
  | intermediate2to6h
  | delayed6hOrMore
  deriving DecidableEq, Repr, BEq

def classifyBeMushroomLatency (onsetHours : Nat) : BeMushroomLatencyBand :=
  if onsetHours ≤ 2 then .earlyWithin2h
  else if onsetHours < 6 then .intermediate2to6h
  else .delayed6hOrMore

def beMushroomUrgency (hasSymptoms : Bool) (onsetHours : Nat) : Urgency :=
  if hasSymptoms && (classifyBeMushroomLatency onsetHours == .delayed6hOrMore) then
    .emergency
  else
    .urgent

theorem be_mushroom_6h_delayed_emergency (h : Nat) (hge : 6 ≤ h) :
    classifyBeMushroomLatency h = .delayed6hOrMore ∧
    beMushroomUrgency true h = .emergency := by
  have h1 : ¬ (h ≤ 2) := by omega
  have h2 : ¬ (h < 6) := by omega
  have hcl : classifyBeMushroomLatency h = .delayed6hOrMore := by
    simp [classifyBeMushroomLatency, h1, h2]
  have hb : (BeMushroomLatencyBand.delayed6hOrMore == .delayed6hOrMore) = true := by decide
  exact ⟨hcl, by simp [beMushroomUrgency, hcl, hb]⟩

inductive BeCharcoalSubstance where
  | adsorbable
  | acidOrBase
  | alcoholOrHeavyMetalOrLithium
  | hydrocarbon
  deriving DecidableEq, Repr, BEq

def beCharcoalIndicated (sub : BeCharcoalSubstance) (withinOneHour : Bool)
    (airwayProtected : Bool) : Bool :=
  airwayProtected && withinOneHour && (sub == .adsorbable)

theorem be_charcoal_exclusions (sub : BeCharcoalSubstance) (w a : Bool) :
    (a = false → beCharcoalIndicated sub w a = false) ∧
    (sub = .acidOrBase → beCharcoalIndicated sub w a = false) ∧
    (sub = .alcoholOrHeavyMetalOrLithium → beCharcoalIndicated sub w a = false) ∧
    (sub = .hydrocarbon → beCharcoalIndicated sub w a = false) := by
  cases sub <;> cases w <;> cases a <;> decide

/-! ## Dutch (`nl`) Clause-Bounded Negation Safety (`nog` = "still") -/

def dutchNegators : List String :=
  [ "niet", "nooit", "geen", "zonder", "noch" ]

def checkDutchNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ dutchNegators then some token else none
  else none

def dutchNegatorInClause (prefixTokens : List String) : Option String :=
  match checkDutchNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkDutchNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkDutchNegatorAt prefixTokens 3

/-- Safety theorem (13th European language): Dutch `"nog"` ("still") NEVER negates a red flag. -/
theorem dutch_nog_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ dutchNegators) :
    dutchNegatorInClause (xs ++ ["nog"]) = none := by
  have h1 : checkDutchNegatorAt (xs ++ ["nog"]) 1 = none := by
    unfold checkDutchNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["nog"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["nog"])[(xs ++ ["nog"]).length - 1] = "nog" := by
      simp [List.getElem_append_right]
    have hnv : "nog" ∉ dutchNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkDutchNegatorAt (xs ++ ["nog"]) d = none := by
    intro d hd
    unfold checkDutchNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["nog"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["nog"])[(xs ++ ["nog"]).length - d] = xs[(xs ++ ["nog"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["nog"]).length - d] ∉ dutchNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [dutchNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem dutch_negation_examples :
    dutchNegatorInClause ["hij", "is", "nog"] = none ∧
    dutchNegatorInClause ["ze", "heeft", "nog", "steeds"] = none ∧
    dutchNegatorInClause ["hij", "is", "niet"] = some "niet" := by
  decide

end ToxRules.Belgium
