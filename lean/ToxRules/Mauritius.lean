import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Mauritian Clinical Emergency Toxicology Rules (`MU` — SAMU `114` / `999` / `112`)

Formalizes clinical emergency toxicology routing for Mauritius (SAMU Ambulance `114` / General
`999` & `112`), contrasted formally with Turkey (`TR`) where `114` is the UZEM National Poison
Information Center, plus agrochemical paraquat oxygen-avoidance safety invariants.
-/

namespace ToxRules.Mauritius

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem mu_routing_114_invariants :
    directoryMU.medicalEmergencyNumber = "114" ∧
    "114" ∈ allowedNumberDigits (some directoryMU) ∧
    "999" ∈ allowedNumberDigits (some directoryMU) ∧
    "112" ∈ allowedNumberDigits (some directoryMU) ∧
    (triageParaquat 95).allowSupplementalOxygen = false ∧
    (triageParaquat 85).allowSupplementalOxygen = true := by
  decide

end ToxRules.Mauritius
