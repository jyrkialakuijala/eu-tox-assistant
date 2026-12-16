import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Mongolian Clinical Emergency Toxicology Rules (`MN` — Ambulance `103`)

Formalizes clinical emergency routing for Mongolia (`103` Ambulance; `102` Police, `101` Fire)
and **Winter Carbon Monoxide (CO) High-Flow Oxygen Therapy** — formally contrasted against
paraquat oxygen-avoidance (`SpO₂ ≥ 90%`)!
-/

namespace ToxRules.Mongolia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

structure CoPoisoningGuidance where
  urgency : Urgency
  highFlow100PercentOxygen : Bool   -- ALWAYS true regardless of SpO2 (pulse ox reads falsely normal!)
  trustStandardPulseOximetry : Bool -- ALWAYS false (SpO2 cannot distinguish COHb from O2Hb!)
  deriving DecidableEq, Repr, BEq

def triageCarbonMonoxide : CoPoisoningGuidance :=
  { urgency := .emergency
    highFlow100PercentOxygen := true
    trustStandardPulseOximetry := false }

/-- **Oxygen Dichotomy Theorem (CO vs. Paraquat)**:
    Suspected carbon monoxide poisoning ALWAYS mandates high-flow 100% oxygen even when SpO₂
    reads 98% (standard pulse oximetry is blind to carboxyhaemoglobin!), the EXACT opposite
    of paraquat poisoning where oxygen is FORBIDDEN when `SpO₂ ≥ 90%`! -/
theorem mn_co_oxygen_opposite_of_paraquat_and_routing :
    directoryMN.medicalEmergencyNumber = "103" ∧
    "103" ∈ allowedNumberDigits (some directoryMN) ∧
    triageCarbonMonoxide.highFlow100PercentOxygen = true ∧
    triageCarbonMonoxide.trustStandardPulseOximetry = false ∧
    (triageParaquat 98).allowSupplementalOxygen = false := by
  decide

end ToxRules.Mongolia
