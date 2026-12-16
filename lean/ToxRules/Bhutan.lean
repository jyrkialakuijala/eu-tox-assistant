import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Bhutanese Clinical Emergency Toxicology Rules (`BT` — Ambulance `112`)

Formalizes clinical emergency routing for Bhutan (Ambulance `112`, Royal Bhutan Police `113`,
Fire `110`, `rbp.gov.bt`) and Himalayan pit-viper / organophosphate invariants.
-/

namespace ToxRules.Bhutan

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem bt_routing_112_and_clinical_invariants :
    directoryBT.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryBT) ∧
    (triageParaffinKerosene true).allowEmesis = false := by
  decide

end ToxRules.Bhutan
