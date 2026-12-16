import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Canada

/-!
# Panamanian Clinical Emergency Toxicology Rules (`PA` — `911` / CIIMET-CIAT `+507 523-4948`)

Formalizes Panamanian emergency toxicology protocols (CIIMET/CIAT Universidad de Panamá / MINSA):
- Emergency **`911`** and CIIMET/CIAT **`523-4948`** (`07:00–18:00`, out-of-hours `911`).
- *Bothrops asper* (*equis*) pit-viper ophidism, *Tityus* pediatric scorpionism, and toxic alcohol /
  diethylene glycol (DEG) vigilance.
-/

namespace ToxRules.Panama

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore
open ToxRules.Canada

theorem pa_routing_and_clinical_invariants :
    directoryPA.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryPA) ∧
    "5234948" ∈ allowedNumberDigits (some directoryPA) ∧
    (manageScorpionSting .grade3CardiopulmonaryShock 2).urgency = .emergency ∧
    (triageCaToxicAlcohol
      { suspectedMethanolOrEthyleneGlycol := true
        hoursOnFomepizole := 0
        severeAcidosisOrVisualOrAki := true }).urgentHemodialysisIndicated = true := by
  decide

end ToxRules.Panama
