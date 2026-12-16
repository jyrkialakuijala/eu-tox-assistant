import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Fiji

/-!
# Palauan Clinical Emergency Toxicology Rules (`PW` — Emergency `911`)

Formalizes clinical emergency routing for Palau (`911`) and Pacific ciguatera reef-fish
poisoning invariants.
-/

namespace ToxRules.Palau

open ToxRules.Routing
open ToxRules.Fiji

theorem pw_routing_911_and_ciguatera_invariants :
    directoryPW.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryPW) ∧
    (triagePacificCiguatera true).cookingDestroysToxin = false := by
  decide

end ToxRules.Palau
