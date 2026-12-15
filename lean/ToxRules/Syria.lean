import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Syrian Clinical Emergency Toxicology Rules (`SY` — Ambulance `110`)

Formalizes clinical emergency routing for Syria (Ambulance `110`; explicitly excluding `112`
which is Police in Syria, and `113` which is Fire) plus Levantine organophosphate and scorpion
envenomation safety invariants.
-/

namespace ToxRules.Syria

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem sy_routing_110_and_clinical_invariants :
    directorySY.medicalEmergencyNumber = "110" ∧
    "110" ∈ allowedNumberDigits (some directorySY) ∧
    "112" ∉ directorySY.emergencyNumbers ∧
    "113" ∉ directorySY.emergencyNumbers ∧
    (manageScorpionSting .grade3CardiopulmonaryShock 1).urgency = .emergency ∧
    (manageScorpionSting .grade3CardiopulmonaryShock 1).prazosinIndicated = true := by
  decide

end ToxRules.Syria
