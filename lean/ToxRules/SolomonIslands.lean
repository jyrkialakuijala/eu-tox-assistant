import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Fiji

/-!
# Solomon Islands Clinical Emergency Toxicology Rules (`SB` — `911` / `999`)

Formalizes clinical emergency routing for the Solomon Islands (`911` / `999`) and Pacific
ciguatera reef-fish poisoning invariants.
-/

namespace ToxRules.SolomonIslands

open ToxRules.Routing
open ToxRules.Fiji

theorem sb_routing_911_and_ciguatera_invariants :
    directorySB.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directorySB) ∧
    "999" ∈ allowedNumberDigits (some directorySB) ∧
    (triagePacificCiguatera true).cookingDestroysToxin = false := by
  decide

end ToxRules.SolomonIslands
