import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Chile

/-!
# Uruguayan Clinical Emergency Toxicology Rules (`UY` — `911` / CIAT `1722`)

Formalizes Uruguayan emergency toxicology protocols (CIAT Hospital de Clínicas UdelaR):
- Emergency **`911`** and 24/7 **CIAT** **`1722`**.
- *Bothrops alternatus* (*crucera*) pit-viper ophidism (strict PIT ban) and *Loxosceles*
  cutaneous-visceral loxoscelism emergency escalation.
-/

namespace ToxRules.Uruguay

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore
open ToxRules.Chile

theorem uy_routing_and_clinical_invariants :
    directoryUY.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryUY) ∧
    "1722" ∈ allowedNumberDigits (some directoryUY) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true ∧
    (triageClLoxosceles
      { suspectedArañaDeRincon := true
        darkUrineHematuriaOrJaundice := true
        feverOrSystemicHemolysis := false }).urgency = .emergency := by
  decide

end ToxRules.Uruguay
