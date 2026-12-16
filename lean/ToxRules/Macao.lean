import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.HongKong

/-!
# Macanese Clinical Emergency Toxicology Rules (`MO` — Emergency `999`)

Formalizes clinical emergency routing for Macao (`999`) and herbal aconite cardiotoxicity
safety invariants.
-/

namespace ToxRules.Macao

open ToxRules.Routing
open ToxRules.HongKong

theorem mo_routing_999_and_aconite_invariants :
    directoryMO.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryMO) ∧
    triageAconiteHerbal.continuousEcgAndDefibReadiness = true := by
  decide

end ToxRules.Macao
