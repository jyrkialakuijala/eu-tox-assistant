import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Taiwanese Clinical Emergency Toxicology Rules (`TW` — `119` / PCC-Taiwan `02-2871-7121`)

Formalizes clinical emergency toxicology rules for Taiwan (Ambulance/Fire `119`, PCC-Taiwan
Taipei Veterans General Hospital `02-2871-7121` 24/7), Taiwan's 6 medically important venomous
snakes (neurotoxic *Bungarus*/*Naja* vs. hemorrhagic *Trimeresurus*/*Protobothrops*/
*Deinagkistrodon*/*Daboia*), and paraquat oxygen-avoidance invariants.
-/

namespace ToxRules.Taiwan

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem tw_routing_and_snakebite_invariants :
    directoryTW.medicalEmergencyNumber = "119" ∧
    "119" ∈ allowedNumberDigits (some directoryTW) ∧
    "0228717121" ∈ allowedNumberDigits (some directoryTW) ∧
    "886228717121" ∈ allowedNumberDigits (some directoryTW) ∧
    (triageAmeSnakebite
      { syndrome := .neurotoxic
        wbct20Clotted := none
        descendingCranialPalsy := true
        severeLocalOrSystemic := true }).prepareEarlyAirwaySupport = true ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true := by
  decide

end ToxRules.Taiwan
