import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Guinea-Bissau Clinical Emergency Toxicology Rules (`GW` — `112` / `119`)

Formalizes clinical emergency routing for Guinea-Bissau (`112` / `119`) and West African
*Echis* hemotoxic snakebite 20WBCT & paraffin aspiration safety invariants.
-/

namespace ToxRules.GuineaBissau

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem gw_routing_112_and_echis_invariants :
    directoryGW.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryGW) ∧
    "119" ∈ allowedNumberDigits (some directoryGW) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).systemicAntivenomIndicated = true := by
  decide

end ToxRules.GuineaBissau
