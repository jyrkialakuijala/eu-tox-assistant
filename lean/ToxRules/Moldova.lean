import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Romania

/-!
# Moldovan Clinical Emergency Toxicology Rules (`MD` — Unified Emergency `112`)
-/

namespace ToxRules.Moldova

open ToxRules.Routing

theorem md_routing_112_invariants :
    directoryMD.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryMD) := by
  decide

end ToxRules.Moldova
