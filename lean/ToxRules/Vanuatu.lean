import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Fiji

/-!
# Vanuatuan Clinical Emergency Toxicology Rules (`VU` — `112` / ProMedical `115`)

Formalizes clinical emergency routing for Vanuatu (Vila Central Hospital `112` / ProMedical
`115`, `trbr.vu`) and Pacific ciguatera reef-fish poisoning invariants.
-/

namespace ToxRules.Vanuatu

open ToxRules.Routing
open ToxRules.Fiji

theorem vu_routing_112_and_ciguatera_invariants :
    directoryVU.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryVU) ∧
    "115" ∈ allowedNumberDigits (some directoryVU) ∧
    (triagePacificCiguatera true).monitorBradycardiaHypotension = true := by
  decide

end ToxRules.Vanuatu
