import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Sierra Leonean Clinical Emergency Toxicology Rules (`SL` — NEMS `117` / `999`)

Formalizes clinical emergency routing for Sierra Leone (Toll-free NEMS National Ambulance
`117` / `999`) and West African paraffin/organophosphate/snakebite invariants.
-/

namespace ToxRules.SierraLeone

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem sl_routing_117_and_clinical_invariants :
    directorySL.medicalEmergencyNumber = "117" ∧
    "117" ∈ allowedNumberDigits (some directorySL) ∧
    "999" ∈ allowedNumberDigits (some directorySL) ∧
    (triageParaffinKerosene true).urgency = .emergency ∧
    (triageParaffinKerosene true).allowEmesis = false := by
  decide

end ToxRules.SierraLeone
