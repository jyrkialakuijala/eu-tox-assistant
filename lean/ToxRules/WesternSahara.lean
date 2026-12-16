import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Western Sahara Clinical Emergency Toxicology Rules (`EH` — `15` / `150` / `112`)

Formalizes clinical emergency routing for Western Sahara (Civil Protection / Ambulance `15` /
`150` / `112`) and Saharan scorpion envenomation prazosin & SAV invariants.
-/

namespace ToxRules.WesternSahara

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem eh_routing_15_and_scorpion_invariants :
    directoryEH.medicalEmergencyNumber = "15" ∧
    "15" ∈ allowedNumberDigits (some directoryEH) ∧
    "150" ∈ allowedNumberDigits (some directoryEH) ∧
    (manageScorpionSting .grade2AutonomicStorm 2).prazosinIndicated = true := by
  decide

end ToxRules.WesternSahara
