import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Gibraltarian Clinical Emergency Toxicology Rules (`GI` — `999` / `112` & GHA `111`)

Formalizes clinical emergency routing for Gibraltar (`999` / `112` + Gibraltar Health Authority
24/7 free medical advice line `GHA 111`, `gha.gi`).
-/

namespace ToxRules.Gibraltar

open ToxRules.Routing

theorem gi_routing_999_and_gha_111_invariants :
    directoryGI.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryGI) ∧
    "112" ∈ allowedNumberDigits (some directoryGI) ∧
    "111" ∈ allowedNumberDigits (some directoryGI) := by
  decide

end ToxRules.Gibraltar
