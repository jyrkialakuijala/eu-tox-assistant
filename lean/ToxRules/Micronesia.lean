import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Fiji

/-!
# Micronesian Clinical Emergency Toxicology Rules (`FM` — Emergency `911`)

Formalizes clinical emergency routing for the Federated States of Micronesia (`911`)
and Pacific ciguatera reef-fish poisoning invariants.
-/

namespace ToxRules.Micronesia

open ToxRules.Routing
open ToxRules.Fiji

theorem fm_routing_911_and_ciguatera_invariants :
    directoryFM.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryFM) ∧
    (triagePacificCiguatera true).allowLayEmesis = false := by
  decide

end ToxRules.Micronesia
