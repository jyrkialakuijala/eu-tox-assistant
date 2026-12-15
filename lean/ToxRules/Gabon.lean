import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Gabonese Clinical Emergency Toxicology Rules (`GA` — SAMU `1300` / Samu Social `1488`)

Formalizes clinical emergency routing for Gabon (SAMU `1300`, Samu Social Gabonais `1488`,
Fire `18`) and Central African neurotoxic snakebite & paraffin invariants.
-/

namespace ToxRules.Gabon

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ga_routing_1300_and_clinical_invariants :
    directoryGA.medicalEmergencyNumber = "1300" ∧
    "1300" ∈ allowedNumberDigits (some directoryGA) ∧
    "1488" ∈ allowedNumberDigits (some directoryGA) ∧
    (triageAmeSnakebite
      { syndrome := .neurotoxic
        wbct20Clotted := none
        descendingCranialPalsy := true
        severeLocalOrSystemic := true }).prepareEarlyAirwaySupport = true := by
  decide

end ToxRules.Gabon
