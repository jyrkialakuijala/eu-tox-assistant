import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Canada

/-!
# Ecuadorian Clinical Emergency Toxicology Rules (`EC` — ECU `911` / CIATOX `1800 836 366`)

Formalizes Ecuadorian emergency toxicology protocols (CIATOX MSP / ECU 911):
- Emergency **`911`** and 24/7 **CIATOX** **`1800 836 366`**.
- Illicit methanol-adulterated *licor artesanal* (*punta*) outbreaks (immediate ADH blockade +
  hemodialysis escalation) and *Bothrops* ophidism (strict PIT ban).
-/

namespace ToxRules.Ecuador

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore
open ToxRules.Canada

theorem ec_routing_and_clinical_invariants :
    directoryEC.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryEC) ∧
    "1800836366" ∈ allowedNumberDigits (some directoryEC) ∧
    (triageCaToxicAlcohol
      { suspectedMethanolOrEthyleneGlycol := true
        hoursOnFomepizole := 0
        severeAcidosisOrVisualOrAki := true }).urgency = .emergency ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true := by
  decide

end ToxRules.Ecuador
