import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.NegationCore

/-!
# Paraguayan Clinical Emergency Toxicology Rules (`PY` — SEME `141` / CNTOX `021 220 418`)

Formalizes Paraguayan emergency toxicology protocols (CNTOX MSPBS / SEME):
1. **Routing**: SEME Ambulance **`141`** / **`911`**, **CNTOX** **`021 220 418`** (`+595 21 220 418`).
2. **Clinical**: *Bothrops* (*mbói kuatia*) pit-viper ophidism and agricultural paraquat /
   organophosphate emergencies.
3. **Guaraní Clause-Bounded Negation Safety (Language #86)**:
   - `"gueteri"` (`still`) NEVER negates in the 3-token clause window (unlike `"nahániri"`).
-/

namespace ToxRules.Paraguay

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore
open ToxRules.NegationCore

def guaraniNegationWords : List String := ["nahániri", "nahaniri", "ndaha'éi", "nd", "na"]

theorem guarani_gueteri_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ guaraniNegationWords) :
    clauseNegatorIn guaraniNegationWords (xs ++ ["gueteri"]) = none :=
  word_outside_negators_never_negates guaraniNegationWords "gueteri" (by decide) xs hNoNeg

theorem py_routing_and_clinical_invariants :
    directoryPY.medicalEmergencyNumber = "141" ∧
    "141" ∈ allowedNumberDigits (some directoryPY) ∧
    "021220418" ∈ allowedNumberDigits (some directoryPY) ∧
    (triageParaquat 95).allowSupplementalOxygen = false := by
  decide

end ToxRules.Paraguay
