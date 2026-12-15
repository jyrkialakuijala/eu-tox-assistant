import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Democratic Republic of the Congo Clinical Emergency Toxicology Rules (`CD` — `112` / ED Fallback)

Formalizes clinical emergency routing for the DRC (`112` / `118`, direct hospital emergency
transport fallback) and Central African neurotoxic/cytotoxic snakebite invariants.
-/

namespace ToxRules.DRCongo

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem cd_routing_112_and_snakebite_invariants :
    directoryCD.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryCD) ∧
    directoryCD.ifNoPublicLine.isSome = true ∧
    (triageAmeSnakebite
      { syndrome := .cytotoxic
        wbct20Clotted := none
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidTourniquetCutSuction = true ∧
    (triageAmeSnakebite
      { syndrome := .cytotoxic
        wbct20Clotted := none
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true := by
  decide

end ToxRules.DRCongo
