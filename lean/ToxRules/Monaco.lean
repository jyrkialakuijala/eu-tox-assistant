import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Monégasque Clinical Emergency Toxicology Rules (`MC` — `18` / `112`)

Formalizes clinical emergency routing for Monaco (Sapeurs-Pompiers Medical Emergency `18` /
`112`) — explicitly excluding neighbouring France's SAMU `15` from Monaco's allowlist!
-/

namespace ToxRules.Monaco

open ToxRules.Routing

theorem mc_routing_18_invariants :
    directoryMC.medicalEmergencyNumber = "18" ∧
    "18" ∈ allowedNumberDigits (some directoryMC) ∧
    "112" ∈ allowedNumberDigits (some directoryMC) ∧
    "15" ∉ allowedNumberDigits (some directoryMC) := by
  decide

end ToxRules.Monaco
