import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Réunion Clinical Emergency Toxicology Rules (`RE` — SAMU `15` & CAPTV Marseille)

Formalizes clinical emergency routing for La Réunion (SAMU `15` / `112` + 24/7 cross-ocean
toxicology consultation via **CAPTV Marseille** `+33 4 91 75 25 25`) and agrochemical paraquat
oxygen-avoidance invariants.
-/

namespace ToxRules.Reunion

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem re_routing_15_and_captv_marseille_invariants :
    directoryRE.medicalEmergencyNumber = "15" ∧
    "15" ∈ allowedNumberDigits (some directoryRE) ∧
    "0491752525" ∈ allowedNumberDigits (some directoryRE) ∧
    "33491752525" ∈ allowedNumberDigits (some directoryRE) ∧
    (triageParaquat 95).allowSupplementalOxygen = false := by
  decide

end ToxRules.Reunion
