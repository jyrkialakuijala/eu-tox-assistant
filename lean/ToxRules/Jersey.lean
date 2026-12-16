import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Jersey Clinical Emergency Toxicology Rules (`JE` — `999` / `112`, NO UK NHS `111`)

Formalizes clinical emergency routing for Jersey (`999` / `112`, Jersey General Hospital ED) —
explicitly excluding UK `NHS 111`, which does not operate in the Channel Islands!
-/

namespace ToxRules.Jersey

open ToxRules.Routing

theorem je_routing_999_excludes_111 :
    directoryJE.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryJE) ∧
    "112" ∈ allowedNumberDigits (some directoryJE) ∧
    "111" ∉ allowedNumberDigits (some directoryJE) := by
  decide

end ToxRules.Jersey
