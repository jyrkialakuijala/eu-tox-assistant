import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Libyan Clinical Emergency Toxicology Rules (`LY` — `193` / `1515` / EMSC `1412`)

Formalizes clinical emergency routing for Libya (Ambulance `193`, Unified `1515`, EMSC `1412`)
and North African scorpion envenomation (*Androctonus* / *Leiurus* prazosin + SAV) invariants.
-/

namespace ToxRules.Libya

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ly_routing_193_and_scorpion_invariants :
    directoryLY.medicalEmergencyNumber = "193" ∧
    "193" ∈ allowedNumberDigits (some directoryLY) ∧
    "1515" ∈ allowedNumberDigits (some directoryLY) ∧
    "1412" ∈ allowedNumberDigits (some directoryLY) ∧
    (manageScorpionSting .grade2AutonomicStorm 2).prazosinIndicated = true ∧
    (manageScorpionSting .grade2AutonomicStorm 2).withinOptimal3HourSavWindow = true := by
  decide

end ToxRules.Libya
