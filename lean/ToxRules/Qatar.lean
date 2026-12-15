import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Qatari Clinical Emergency Toxicology Rules (`QA` — Sidra Qatar Poison Center `4003 1111` / `999`)

Formalizes clinical emergency toxicology rules for Qatar (Sidra Medicine Qatar Poison Center
`+974 4003 1111`, open **09:00–01:00 daily**, Emergency `999`):
1. **Overnight Midnight-Wrap Opening Hours (`09:00–01:00`, closed `01:00–09:00`)**:
   First formalized poison centre whose operating window wraps across midnight (`m < 60 ∨ 540 ≤ m`),
   proving exact boundary behavior (`00:30` open, `01:00` closed, `08:59` closed, `09:00` open)
   and immediate out-of-hours routing to `999` / Sidra ED (`neverWaitUntil9am = true`).
-/

namespace ToxRules.Qatar

open ToxRules.Routing

/-- Exact midnight-wrapping open-hours predicate for Qatar Poison Center (`09:00–01:00`):
    open when `localMinute < 60` (`00:00–00:59`) OR `540 ≤ localMinute` (`09:00–23:59`). -/
def isQatarPoisonCenterOpen (localMinute : Nat) : Bool :=
  decide (localMinute < 60 ∨ 540 ≤ localMinute)

inductive QaContactTarget where
  | emergency999
  | sidraQatarPoisonCenter40031111
  | emergencyDepartment999OutOfHours
  deriving DecidableEq, Repr, BEq

def routeQatarCaller (hasRedFlag : Bool) (localMinute : Nat) : Urgency × QaContactTarget :=
  if hasRedFlag then (.emergency, .emergency999)
  else if isQatarPoisonCenterOpen localMinute then (.urgent, .sidraQatarPoisonCenter40031111)
  else (.urgent, .emergencyDepartment999OutOfHours)

/-- **Qatar Overnight Wrap-Around Hours Safety Theorem (`09:00–01:00`)**:
    1. Open at `00:30` (`30`) and `09:00` (`540`) and `23:30` (`1410`);
       closed at `01:00` (`60`) and `08:59` (`539`).
    2. Between `01:00` and `08:59` (`60 ≤ m < 540`), callers route immediately to `999` / ED
       and are NEVER told to wait until 09:00.
    3. Red flags ALWAYS force `999` (`Urgency.emergency`) at any minute. -/
theorem qa_overnight_wrap_hours_and_routing_safety (redFlag : Bool) (m : Nat) :
    isQatarPoisonCenterOpen 30 = true ∧
    isQatarPoisonCenterOpen 60 = false ∧
    isQatarPoisonCenterOpen 539 = false ∧
    isQatarPoisonCenterOpen 540 = true ∧
    isQatarPoisonCenterOpen 1410 = true ∧
    Urgency.urgent ≤ (routeQatarCaller redFlag m).1 ∧
    (redFlag = true → routeQatarCaller redFlag m = (.emergency, .emergency999)) ∧
    (redFlag = false → (60 ≤ m ∧ m < 540) →
      (routeQatarCaller redFlag m).2 = .emergencyDepartment999OutOfHours) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · cases redFlag
    · simp only [routeQatarCaller, Bool.false_eq_true, ↓reduceIte]; split <;> decide
    · simp only [routeQatarCaller, ↓reduceIte]; decide
  · intro hr; simp [routeQatarCaller, hr]
  · intro hr ⟨hlo, hhi⟩
    have hclosed : isQatarPoisonCenterOpen m = false := by
      unfold isQatarPoisonCenterOpen
      have hnot : ¬ (m < 60 ∨ 540 ≤ m) := by omega
      simp [hnot]
    simp [routeQatarCaller, hr, hclosed]

end ToxRules.Qatar
