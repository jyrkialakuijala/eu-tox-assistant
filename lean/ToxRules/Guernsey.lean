import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Guernsey Clinical Emergency Toxicology Rules (`GG` — `999` / `112`, NO UK NHS `111`)

Formalizes clinical emergency routing for the Bailiwick of Guernsey (`999` / `112`, Princess
Elizabeth Hospital ED) — explicitly excluding UK `NHS 111`!
-/

namespace ToxRules.Guernsey

open ToxRules.Routing

theorem gg_routing_999_excludes_111 :
    directoryGG.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryGG) ∧
    "112" ∈ allowedNumberDigits (some directoryGG) ∧
    "111" ∉ allowedNumberDigits (some directoryGG) := by
  decide

end ToxRules.Guernsey
