import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Cabo Verdean Clinical Emergency Toxicology Rules (`CV` — Medical Emergency `130` / `112`)

Formalizes clinical emergency routing for Cabo Verde (Hospitals / Medical Emergency `130` /
`112`) and household paraffin/organophosphate emergency invariants.
-/

namespace ToxRules.CaboVerde

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem cv_routing_130_and_clinical_invariants :
    directoryCV.medicalEmergencyNumber = "130" ∧
    "130" ∈ allowedNumberDigits (some directoryCV) ∧
    "112" ∈ allowedNumberDigits (some directoryCV) ∧
    (triageParaffinKerosene false).allowEmesis = false ∧
    6 ≤ (triageParaffinKerosene false).minRespiratoryObsHours := by
  decide

end ToxRules.CaboVerde
