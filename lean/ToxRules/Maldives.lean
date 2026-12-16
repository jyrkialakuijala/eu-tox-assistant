import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Maldivian Clinical Emergency Toxicology Rules (`MV` — Ambulance `102`)

Formalizes clinical emergency routing for Maldives (Ambulance `102`, explicitly excluding `119`
Police — contrasted with Japan/South Korea `119` Ambulance) and hydrocarbon/paraquat invariants.
-/

namespace ToxRules.Maldives

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem mv_routing_102_and_clinical_invariants :
    directoryMV.medicalEmergencyNumber = "102" ∧
    "102" ∈ allowedNumberDigits (some directoryMV) ∧
    "119" ∉ allowedNumberDigits (some directoryMV) ∧
    (triageParaquat 95).allowSupplementalOxygen = false := by
  decide

end ToxRules.Maldives
