import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Liberian Clinical Emergency Toxicology Rules (`LR` — `911` / MOH Ambulance `5888`)

Formalizes clinical emergency routing for Liberia (Universal `911` / MOH 24/7 National
Ambulance `5888`) and West African paraffin & neurotoxic snakebite invariants.
-/

namespace ToxRules.Liberia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem lr_routing_911_and_clinical_invariants :
    directoryLR.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryLR) ∧
    "5888" ∈ allowedNumberDigits (some directoryLR) ∧
    (triageParaffinKerosene false).allowGastricLavage = false := by
  decide

end ToxRules.Liberia
