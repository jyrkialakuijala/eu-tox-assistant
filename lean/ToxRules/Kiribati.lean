import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Fiji

/-!
# I-Kiribati Clinical Emergency Toxicology Rules (`KI` — Ambulance `994`)

Formalizes clinical emergency routing for Kiribati (Ambulance `994`, Police `992`, Fire `993`)
and Pacific ciguatera reef-fish poisoning invariants.
-/

namespace ToxRules.Kiribati

open ToxRules.Routing
open ToxRules.Fiji

theorem ki_routing_994_and_ciguatera_invariants :
    directoryKI.medicalEmergencyNumber = "994" ∧
    "994" ∈ allowedNumberDigits (some directoryKI) ∧
    (triagePacificCiguatera true).cookingDestroysToxin = false := by
  decide

end ToxRules.Kiribati
