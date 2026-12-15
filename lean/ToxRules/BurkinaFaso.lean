import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Burkinabé Clinical Emergency Toxicology Rules (`BF` — Sapeurs-Pompiers `18` / `112`)

Formalizes clinical emergency routing for Burkina Faso (`18` / `112`) and West African Sahel
*Echis ocellatus* hemotoxic snakebite 20WBCT antivenom invariants.
-/

namespace ToxRules.BurkinaFaso

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem bf_routing_18_and_echis_invariants :
    directoryBF.medicalEmergencyNumber = "18" ∧
    "18" ∈ allowedNumberDigits (some directoryBF) ∧
    "112" ∈ allowedNumberDigits (some directoryBF) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).systemicAntivenomIndicated = true := by
  decide

end ToxRules.BurkinaFaso
