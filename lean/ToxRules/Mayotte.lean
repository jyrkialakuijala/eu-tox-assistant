import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Mayotte Clinical Emergency Toxicology Rules (`YT` — SAMU `15` & CAPTV Marseille)

Formalizes clinical emergency routing for Mayotte (SAMU `15` / `112` + 24/7 cross-ocean
toxicology consultation via **CAPTV Marseille** `+33 4 91 75 25 25`) and household
paraffin/kerosene safety invariants.
-/

namespace ToxRules.Mayotte

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem yt_routing_15_and_captv_marseille_invariants :
    directoryYT.medicalEmergencyNumber = "15" ∧
    "15" ∈ allowedNumberDigits (some directoryYT) ∧
    "0491752525" ∈ allowedNumberDigits (some directoryYT) ∧
    "33491752525" ∈ allowedNumberDigits (some directoryYT) ∧
    (triageParaffinKerosene true).allowEmesis = false := by
  decide

end ToxRules.Mayotte
