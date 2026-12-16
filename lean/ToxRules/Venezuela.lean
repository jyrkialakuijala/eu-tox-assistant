import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Venezuelan Clinical Emergency Toxicology Rules (`VE` — VEN `911` / CIATOX UCV `0212 605 2686`)

Formalizes Venezuelan emergency toxicology protocols (CIATOX Universidad Central de Venezuela / VEN 911):
- Emergency **`911`** and **CIATOX UCV** **`0212 605 2686`** (`+58 212 605 2686`).
- *Tityus* scorpionism (Mérida / Miranda / Sucre pediatric autonomic storm & myocarditis/pulmonary
  edema) and *Bothrops* / *Crotalus* ophidism.
-/

namespace ToxRules.Venezuela

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ve_routing_and_clinical_invariants :
    directoryVE.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryVE) ∧
    "02126052686" ∈ allowedNumberDigits (some directoryVE) ∧
    (manageScorpionSting .grade3CardiopulmonaryShock 2).urgency = .emergency ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true := by
  decide

end ToxRules.Venezuela
