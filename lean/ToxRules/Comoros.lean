import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Comorian Clinical Emergency Toxicology Rules (`KM` — Dispatch `17` / Ambulance `772-03-73`)

Formalizes clinical emergency routing for Comoros (`17` / `772-03-73`) and household
paraffin/kerosene aspiration protection invariants.
-/

namespace ToxRules.Comoros

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem km_routing_17_and_paraffin_invariants :
    directoryKM.medicalEmergencyNumber = "17" ∧
    "17" ∈ allowedNumberDigits (some directoryKM) ∧
    "7720373" ∈ allowedNumberDigits (some directoryKM) ∧
    (triageParaffinKerosene true).allowEmesis = false ∧
    (triageParaffinKerosene true).allowActivatedCharcoal = false := by
  decide

end ToxRules.Comoros
