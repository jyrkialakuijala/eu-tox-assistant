import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Malian Clinical Emergency Toxicology Rules (`ML` — Medical Emergency `15` / `112`)

Formalizes clinical emergency routing for Mali (`15` / `112`) and Sahelian *Echis* hemotoxic
snakebite 20WBCT antivenom & organophosphate atropinization invariants.
-/

namespace ToxRules.Mali

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ml_routing_15_and_echis_invariants :
    directoryML.medicalEmergencyNumber = "15" ∧
    "15" ∈ allowedNumberDigits (some directoryML) ∧
    "112" ∈ allowedNumberDigits (some directoryML) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).systemicAntivenomIndicated = true := by
  decide

end ToxRules.Mali
