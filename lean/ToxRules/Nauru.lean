import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Fiji

/-!
# Nauruan Clinical Emergency Toxicology Rules (`NR` — Ambulance `111`)

Formalizes clinical emergency routing for Nauru (Ambulance `111`, Police `110`, Fire `112`)
and Pacific ciguatera reef-fish poisoning invariants.
-/

namespace ToxRules.Nauru

open ToxRules.Routing
open ToxRules.Fiji

theorem nr_routing_111_and_ciguatera_invariants :
    directoryNR.medicalEmergencyNumber = "111" ∧
    "111" ∈ allowedNumberDigits (some directoryNR) ∧
    (triagePacificCiguatera true).allowLayEmesis = false := by
  decide

end ToxRules.Nauru
