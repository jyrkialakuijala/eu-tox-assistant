import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Nigerien Clinical Emergency Toxicology Rules (`NE` — Ambulance `15` / Fire `18`)

Formalizes clinical emergency routing for Niger (`15` / `18`) and Sahelian scorpion (*Leiurus* /
*Androctonus*) prazosin & *Echis* 20WBCT clinical invariants.
-/

namespace ToxRules.Niger

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ne_routing_15_and_scorpion_invariants :
    directoryNE.medicalEmergencyNumber = "15" ∧
    "15" ∈ allowedNumberDigits (some directoryNE) ∧
    "18" ∈ allowedNumberDigits (some directoryNE) ∧
    (manageScorpionSting .grade2AutonomicStorm 2).prazosinIndicated = true ∧
    (manageScorpionSting .grade2AutonomicStorm 2).antivenomIndicated = true := by
  decide

end ToxRules.Niger
