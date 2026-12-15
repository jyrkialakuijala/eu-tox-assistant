import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Croatia

/-!
# Montenegrin Clinical Emergency Toxicology Rules (`ME` — Ambulance `124` / `112`)
-/

namespace ToxRules.Montenegro

open ToxRules.Routing

theorem me_routing_124_invariants :
    directoryME.medicalEmergencyNumber = "124" ∧
    "124" ∈ allowedNumberDigits (some directoryME) ∧
    "112" ∈ allowedNumberDigits (some directoryME) := by
  decide

end ToxRules.Montenegro
