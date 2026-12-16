import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Bolivian Clinical Emergency Toxicology Rules (`BO` — Ambulance `118` / `165`)

Formalizes Bolivian emergency toxicology protocols:
- Medical Ambulance **`118`** / **`165`** (excluding **`110`** National Police and **`119`** Fire!).
- Agricultural organophosphate/paraquat poisoning (dry-lungs atropinization endpoint; avoid
  routine high-flow O₂ in paraquat if `SpO₂ ≥ 90%`) and *Bothrops* ophidism.
-/

namespace ToxRules.Bolivia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem bo_routing_and_clinical_invariants :
    directoryBO.medicalEmergencyNumber = "118" ∧
    "118" ∈ allowedNumberDigits (some directoryBO) ∧
    "165" ∈ allowedNumberDigits (some directoryBO) ∧
    "110" ∉ directoryBO.emergencyNumbers ∧
    "119" ∉ directoryBO.emergencyNumbers ∧
    (evaluateOpAtropinization
      { bronchorrheaOrBronchospasmPresent := true
        pupilsDilatedMydriasis := true
        heartRateBpm := 110
        systolicBpMmHg := 100 }).continueDoublingAtropine = true := by
  decide

end ToxRules.Bolivia
