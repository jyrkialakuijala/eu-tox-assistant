import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Fiji

/-!
# Marshallese Clinical Emergency Toxicology Rules (`MH` — `911` / Majuro `625-4142`)

Formalizes clinical emergency routing for the Marshall Islands (`911` / Majuro Ambulance
`625-4142`, `ocit.mh`) and Pacific ciguatera reef-fish poisoning invariants.
-/

namespace ToxRules.MarshallIslands

open ToxRules.Routing
open ToxRules.Fiji

theorem mh_routing_911_and_ciguatera_invariants :
    directoryMH.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryMH) ∧
    "6254142" ∈ allowedNumberDigits (some directoryMH) ∧
    (triagePacificCiguatera true).monitorBradycardiaHypotension = true := by
  decide

end ToxRules.MarshallIslands
