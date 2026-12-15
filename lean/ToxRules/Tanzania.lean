import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Kenya

/-!
# Tanzanian Clinical Emergency Toxicology Rules (`TZ` — Emergency `112` / Swahili)
-/

namespace ToxRules.Tanzania

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem tz_routing_112_and_paraffin_invariants :
    directoryTZ.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryTZ) ∧
    (triageParaffinKerosene true).allowEmesis = false := by
  decide

end ToxRules.Tanzania
