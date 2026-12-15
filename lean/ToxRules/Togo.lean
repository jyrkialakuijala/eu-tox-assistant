import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Togolese Clinical Emergency Toxicology Rules (`TG` — Ambulance `8200` / Fire `118`)

Formalizes clinical emergency routing for Togo (`8200` / `118`) and West African *Echis* 20WBCT
& paraffin aspiration protection invariants.
-/

namespace ToxRules.Togo

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem tg_routing_8200_and_clinical_invariants :
    directoryTG.medicalEmergencyNumber = "8200" ∧
    "8200" ∈ allowedNumberDigits (some directoryTG) ∧
    "118" ∈ allowedNumberDigits (some directoryTG) ∧
    (triageParaffinKerosene true).allowActivatedCharcoal = false := by
  decide

end ToxRules.Togo
