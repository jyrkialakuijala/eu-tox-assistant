import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Vatican City Clinical Emergency Toxicology Rules (`VA` — `118` / `112`)

Formalizes clinical emergency routing for Vatican City (`118` / `112`, integrated with Italy's
118 emergency medical network and Rome Centri Antiveleni), completing **100% of all 48 UN/observer
sovereign states in Europe**.
-/

namespace ToxRules.Vatican

open ToxRules.Routing

theorem va_routing_118_invariants :
    directoryVA.medicalEmergencyNumber = "118" ∧
    "118" ∈ allowedNumberDigits (some directoryVA) ∧
    "112" ∈ allowedNumberDigits (some directoryVA) := by
  decide

end ToxRules.Vatican
