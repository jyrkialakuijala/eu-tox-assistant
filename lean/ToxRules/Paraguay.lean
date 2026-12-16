import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Paraguayan Clinical Emergency Toxicology Rules (`PY` — SEME `141` / CNTOX `021 220 418`)

Formalizes Paraguayan emergency toxicology protocols (CNTOX MSPBS / SEME):
1. **Routing**: SEME Ambulance **`141`** / **`911`**, **CNTOX** **`021 220 418`** (`+595 21 220 418`).
2. **Clinical**: *Bothrops* (*mbói kuatia*) pit-viper ophidism and agricultural paraquat /
   organophosphate emergencies.
3. **Guaraní Negation Safety (Language #86)**:
   - `"gueteri"` (`still`) is NEVER a negation marker (unlike Guaraní `"nahániri"`).
-/

namespace ToxRules.Paraguay

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

def guaraniNegationWords : List String := ["nahániri", "nahaniri", "ndaha'éi", "nd", "na"]

theorem guarani_gueteri_never_negates :
    "gueteri" ∉ guaraniNegationWords ∧
    "nahániri" ∈ guaraniNegationWords := by
  decide

theorem py_routing_and_clinical_invariants :
    directoryPY.medicalEmergencyNumber = "141" ∧
    "141" ∈ allowedNumberDigits (some directoryPY) ∧
    "021220418" ∈ allowedNumberDigits (some directoryPY) ∧
    (triageParaquat 95).allowSupplementalOxygen = false := by
  decide

end ToxRules.Paraguay
