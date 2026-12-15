import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Croatia

/-!
# Bosnian Clinical Emergency Toxicology Rules (`BA` — Ambulance `124` / `112`)
-/

namespace ToxRules.Bosnia

open ToxRules.Routing

theorem ba_routing_124_invariants :
    directoryBA.medicalEmergencyNumber = "124" ∧
    "124" ∈ allowedNumberDigits (some directoryBA) ∧
    "112" ∈ allowedNumberDigits (some directoryBA) := by
  decide

end ToxRules.Bosnia
