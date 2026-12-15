import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Guinean Clinical Emergency Toxicology Rules (`GN` — Ambulance `442 020` / Fire `1717`)

Formalizes clinical emergency routing for Guinea (`442 020` / `1717`, hospital ED fallback)
and West African *Echis* 20WBCT hemotoxic snakebite invariants.
-/

namespace ToxRules.Guinea

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem gn_routing_and_echis_invariants :
    directoryGN.medicalEmergencyNumber = "442020" ∧
    "442020" ∈ allowedNumberDigits (some directoryGN) ∧
    "1717" ∈ allowedNumberDigits (some directoryGN) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).forbidPressureBandage = true := by
  decide

end ToxRules.Guinea
