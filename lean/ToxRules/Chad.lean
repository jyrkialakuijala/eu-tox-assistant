import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Chadian Clinical Emergency Toxicology Rules (`TD` — Ambulance `2251-4242` / Fire `18`)

Formalizes clinical emergency routing for Chad (`2251-4242` / `18`) and Sahelian scorpion
prazosin & *Echis* 20WBCT antivenom invariants.
-/

namespace ToxRules.Chad

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem td_routing_and_clinical_invariants :
    directoryTD.medicalEmergencyNumber = "22514242" ∧
    "22514242" ∈ allowedNumberDigits (some directoryTD) ∧
    "18" ∈ allowedNumberDigits (some directoryTD) ∧
    (manageScorpionSting .grade3CardiopulmonaryShock 1).urgency = .emergency := by
  decide

end ToxRules.Chad
