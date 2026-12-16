import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Nicaraguan Clinical Emergency Toxicology Rules (`NI` — Cruz Roja Ambulance `128`)

Formalizes Nicaraguan emergency toxicology protocols (Centro Nacional de Toxicología MINSA / REDCIATOX):
- Cruz Roja Ambulance **`128`** (excluding **`118`** Police and **`115`** Fire!).
- Aluminum phosphide (*pastilla de curar frijoles* — strict NO-WATER / phosphine gas hazard).
-/

namespace ToxRules.Nicaragua

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ni_routing_and_clinical_invariants :
    directoryNI.medicalEmergencyNumber = "128" ∧
    "128" ∈ allowedNumberDigits (some directoryNI) ∧
    "118" ∉ directoryNI.emergencyNumbers ∧
    "115" ∉ directoryNI.emergencyNumbers ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false := by
  decide

end ToxRules.Nicaragua
