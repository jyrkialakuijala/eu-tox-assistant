import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Omani Clinical Emergency Toxicology Rules (`OM` — Emergency `9999` / MOH `2444 1999`)

Formalizes clinical emergency toxicology routing for Oman (`9999` police/ambulance emergency,
MOH Contact Center `+968 2444 1999` fallback) and Arabian Peninsula *Echis*/*Cerastes*
viper & scorpion clinical invariants.
-/

namespace ToxRules.Oman

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem om_routing_9999_and_fallback_invariants :
    directoryOM.medicalEmergencyNumber = "9999" ∧
    "9999" ∈ allowedNumberDigits (some directoryOM) ∧
    "24441999" ∈ allowedNumberDigits (some directoryOM) ∧
    "96824441999" ∈ allowedNumberDigits (some directoryOM) ∧
    directoryOM.publicLineAvailable = false := by
  decide

end ToxRules.Oman
