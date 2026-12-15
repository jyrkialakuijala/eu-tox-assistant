import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Kuwaiti Clinical Emergency Toxicology Rules (`KW` — Poison Control `1804774` / `112`)
-/

namespace ToxRules.Kuwait

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem kw_routing_and_clinical_invariants :
    directoryKW.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryKW) ∧
    "1804774" ∈ allowedNumberDigits (some directoryKW) ∧
    (manageScorpionSting .grade2AutonomicStorm 1).prazosinIndicated = true := by
  decide

end ToxRules.Kuwait
