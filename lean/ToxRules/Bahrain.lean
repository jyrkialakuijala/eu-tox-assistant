import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Bahraini Clinical Emergency Toxicology Rules (`BH` — Emergency `999`)
-/

namespace ToxRules.Bahrain

open ToxRules.Routing

theorem bh_routing_999_invariants :
    directoryBH.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryBH) ∧
    directoryBH.ifNoPublicLine.isSome = true := by
  decide

end ToxRules.Bahrain
