import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Lebanese Clinical Emergency Toxicology Rules (`LB` — Red Cross `140` / USJ & AUBMC)
-/

namespace ToxRules.Lebanon

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem lb_routing_140_and_pcc_invariants :
    directoryLB.medicalEmergencyNumber = "140" ∧
    "140" ∈ allowedNumberDigits (some directoryLB) ∧
    "01421265" ∈ allowedNumberDigits (some directoryLB) ∧
    "01350000" ∈ allowedNumberDigits (some directoryLB) := by
  decide

end ToxRules.Lebanon
