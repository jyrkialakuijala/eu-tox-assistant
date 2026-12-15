import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Seychellois Clinical Emergency Toxicology Rules (`SC` — Ambulance `151` / `999`)

Formalizes clinical emergency routing for Seychelles (Dedicated Ambulance `151` / General `999`)
and agrochemical paraquat oxygen-avoidance (`SpO₂ ≥ 90%`) invariants.
-/

namespace ToxRules.Seychelles

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem sc_routing_151_and_paraquat_invariants :
    directorySC.medicalEmergencyNumber = "151" ∧
    "151" ∈ allowedNumberDigits (some directorySC) ∧
    "999" ∈ allowedNumberDigits (some directorySC) ∧
    (triageParaquat 94).allowSupplementalOxygen = false ∧
    (triageParaquat 86).allowSupplementalOxygen = true := by
  decide

end ToxRules.Seychelles
