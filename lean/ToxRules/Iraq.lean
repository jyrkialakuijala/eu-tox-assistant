import ToxRules.Basic
import ToxRules.Routing
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Iraqi Clinical Emergency Toxicology Rules (`IQ` — Ambulance `122`)
-/

namespace ToxRules.Iraq

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem iq_routing_122_and_scorpion_invariants :
    directoryIQ.medicalEmergencyNumber = "122" ∧
    "122" ∈ allowedNumberDigits (some directoryIQ) ∧
    (manageScorpionSting .grade2AutonomicStorm 2).prazosinIndicated = true := by
  decide

end ToxRules.Iraq
