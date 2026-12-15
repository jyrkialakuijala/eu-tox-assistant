import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Tunisian Clinical Emergency Toxicology Rules (`TN` — CAMU `71 335 500` / SAMU `190`)

Formalizes clinical emergency toxicology rules for Tunisia (CAMU CAP Tunis `71 335 500`,
SAMU `190`), including *Androctonus australis* scorpion autonomic storm (prazosin + early SAV)
and Maghrebi Arabic / French negation safety.
-/

namespace ToxRules.Tunisia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem tn_routing_and_scorpion_invariants :
    directoryTN.medicalEmergencyNumber = "190" ∧
    "190" ∈ allowedNumberDigits (some directoryTN) ∧
    "71335500" ∈ allowedNumberDigits (some directoryTN) ∧
    (manageScorpionSting .grade2AutonomicStorm 2).prazosinIndicated = true ∧
    (manageScorpionSting .grade2AutonomicStorm 2).withinOptimal3HourSavWindow = true := by
  decide

end ToxRules.Tunisia
