import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Angolan Clinical Emergency Toxicology Rules (`AO` — `112` / `115` & CIMETOX Malanje)

Formalizes clinical emergency routing for Angola (Emergency `112` / `115` plus WHO-listed
**CIMETOX** — *Centro de Investigação e Informação de Medicamentos e Toxicologia*, Malanje,
`+244 912 225 301` & `+244 943 002 006`) and Southern/Central African toxicology invariants.
-/

namespace ToxRules.Angola

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ao_routing_and_cimetox_invariants :
    directoryAO.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryAO) ∧
    "912225301" ∈ allowedNumberDigits (some directoryAO) ∧
    "244912225301" ∈ allowedNumberDigits (some directoryAO) ∧
    "943002006" ∈ allowedNumberDigits (some directoryAO) ∧
    "244943002006" ∈ allowedNumberDigits (some directoryAO) ∧
    directoryAO.alsoShowEmergencyNumber = true := by
  decide

end ToxRules.Angola
