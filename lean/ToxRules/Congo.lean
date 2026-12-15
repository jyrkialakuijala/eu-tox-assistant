import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Republic of the Congo Clinical Emergency Toxicology Rules (`CG` — Rescue `118` / ED Fallback)

Formalizes clinical emergency routing for Congo-Brazzaville (`118` / `117`, hospital ED fallback)
and Central African hydrocarbon/paraffin aspiration safety invariants.
-/

namespace ToxRules.Congo

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem cg_routing_118_and_paraffin_invariants :
    directoryCG.medicalEmergencyNumber = "118" ∧
    "118" ∈ allowedNumberDigits (some directoryCG) ∧
    (triageParaffinKerosene true).allowEmesis = false ∧
    (triageParaffinKerosene true).allowGastricLavage = false := by
  decide

end ToxRules.Congo
