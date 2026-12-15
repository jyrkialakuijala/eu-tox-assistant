import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# South Sudanese Clinical Emergency Toxicology Rules (`SS` — Emergency `999`)

Formalizes clinical emergency routing for South Sudan (`999`, hospital ED fallback) and
East/Sahelian snakebite 20WBCT & PPD/paraffin safety invariants.
-/

namespace ToxRules.SouthSudan

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ss_routing_999_and_clinical_invariants :
    directorySS.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directorySS) ∧
    triagePpdHairDye.prepareEarlyAirwayOrTracheostomy = true ∧
    (triageParaffinKerosene true).allowGastricLavage = false := by
  decide

end ToxRules.SouthSudan
