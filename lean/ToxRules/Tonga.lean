import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Fiji

/-!
# Tongan Clinical Emergency Toxicology Rules (`TO` — Ambulance `933` / `911`)

Formalizes clinical emergency routing for Tonga (Medical/Ambulance `933` / General `911`)
and Pacific ciguatera reef-fish poisoning invariants.
-/

namespace ToxRules.Tonga

open ToxRules.Routing
open ToxRules.Fiji

theorem to_routing_933_and_ciguatera_invariants :
    directoryTO.medicalEmergencyNumber = "933" ∧
    "933" ∈ allowedNumberDigits (some directoryTO) ∧
    "911" ∈ allowedNumberDigits (some directoryTO) ∧
    (triagePacificCiguatera true).allowLayEmesis = false := by
  decide

end ToxRules.Tonga
