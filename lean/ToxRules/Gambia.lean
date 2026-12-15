import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Gambian Clinical Emergency Toxicology Rules (`GM` — Medical / Ambulance `116` / `117`)

Formalizes clinical emergency routing for The Gambia (`116` / `117`, `gambia.gov.gm`) and
West African *Echis* 20WBCT & paraffin/kerosene invariants.
-/

namespace ToxRules.Gambia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem gm_routing_116_and_clinical_invariants :
    directoryGM.medicalEmergencyNumber = "116" ∧
    "116" ∈ allowedNumberDigits (some directoryGM) ∧
    "117" ∈ allowedNumberDigits (some directoryGM) ∧
    (triageParaffinKerosene true).allowEmesis = false := by
  decide

end ToxRules.Gambia
