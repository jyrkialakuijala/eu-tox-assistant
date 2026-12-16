import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Australia
import ToxRules.Canada

/-!
# Costa Rican Clinical Emergency Toxicology Rules (`CR` — `911` / CNCI `800-4686-9422`)

Formalizes Costa Rican emergency toxicology protocols (CNCI Hospital Nacional de Niños / ICP-UCR):
1. **Routing**: Emergency **`911`**, 24/7 CNCI **`800-4686-9422`** (`800-INTOXICA`) / `+506 2223-1028`.
2. ***Bothrops asper* (*Terciopelo*) & Instituto Clodomiro Picado (ICP-UCR) Polyvalent Antivenom**:
   - Severe cytotoxic/hemotoxic viper envenomation; strict ban on pressure immobilisation bandages
     (PIT), tourniquets, incision, and suction (opposite of Australian elapid PIT).
3. **Adulterated *Guaro* Methanol Poisoning**: Immediate fomepizole/ADH blockade + hemodialysis.
-/

namespace ToxRules.CostaRica

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore
open ToxRules.Australia
open ToxRules.Canada

theorem cr_routing_and_clinical_invariants :
    directoryCR.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryCR) ∧
    "80046869422" ∈ allowedNumberDigits (some directoryCR) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true ∧
    (triageAuBite .australianSnake).usePressureImmobilisation = true ∧
    (triageCaToxicAlcohol
      { suspectedMethanolOrEthyleneGlycol := true
        hoursOnFomepizole := 0
        severeAcidosisOrVisualOrAki := true }).urgency = .emergency := by
  decide

end ToxRules.CostaRica
