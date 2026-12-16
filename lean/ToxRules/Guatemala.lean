import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Guatemalan Clinical Emergency Toxicology Rules (`GT` — `123` / `122` / CIAT `1-801-0029-832`)

Formalizes Guatemalan emergency toxicology protocols (CIAT-USAC / PAHO / REDCIATOX):
- Ambulance **`123`** (Bomberos Municipales) / **`122`** (Bomberos Voluntarios) / **`125`** (Cruz Roja),
  and CIAT-USAC **`1-801-0029-832`** (`+502 2251-3560`).
- Agricultural organophosphate/paraquat poisoning (no routine high-flow O₂ if `SpO₂ ≥ 90%`;
  dry-lungs atropinization endpoint) and *Bothrops asper* (*barba amarilla*) ophidism.
-/

namespace ToxRules.Guatemala

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem gt_routing_and_clinical_invariants :
    directoryGT.medicalEmergencyNumber = "123" ∧
    "123" ∈ allowedNumberDigits (some directoryGT) ∧
    "122" ∈ allowedNumberDigits (some directoryGT) ∧
    "18010029832" ∈ allowedNumberDigits (some directoryGT) ∧
    (triageParaquat 95).allowSupplementalOxygen = false ∧
    (evaluateOpAtropinization
      { bronchorrheaOrBronchospasmPresent := true
        pupilsDilatedMydriasis := true
        heartRateBpm := 110
        systolicBpMmHg := 100 }).continueDoublingAtropine = true := by
  decide

end ToxRules.Guatemala
