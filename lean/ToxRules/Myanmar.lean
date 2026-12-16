import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Myanmar Clinical Emergency Toxicology Rules (`MM` — Ambulance `192`)

Formalizes clinical emergency toxicology routing for Myanmar (`192`, hospital ED fallback) and
*Daboia siamensis* (Eastern Russell's viper) 20WBCT coagulopathy / AKI & anti-pressure-bandage
invariants.
-/

namespace ToxRules.Myanmar

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem mm_routing_192_and_russells_viper_invariants :
    directoryMM.medicalEmergencyNumber = "192" ∧
    "192" ∈ allowedNumberDigits (some directoryMM) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).systemicAntivenomIndicated = true ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true := by
  decide

end ToxRules.Myanmar
