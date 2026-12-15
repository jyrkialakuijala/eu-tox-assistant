import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Central African Republic Clinical Emergency Toxicology Rules (`CF` — `1220` / ED Fallback)

Formalizes clinical emergency routing for the Central African Republic (Bangui Ambulance `1220`
/ hospital ED transport fallback) and Central African *Echis* 20WBCT snakebite invariants.
-/

namespace ToxRules.CentralAfricanRepublic

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem cf_routing_1220_and_echis_invariants :
    directoryCF.medicalEmergencyNumber = "1220" ∧
    "1220" ∈ allowedNumberDigits (some directoryCF) ∧
    directoryCF.ifNoPublicLine.isSome = true ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).forbidPressureBandage = true := by
  decide

end ToxRules.CentralAfricanRepublic
