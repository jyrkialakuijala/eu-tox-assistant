import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Namibian Clinical Emergency Toxicology Rules (`NA` — Universal Mobile `112` / `10111`)

Formalizes clinical emergency toxicology routing for Namibia (Universal Mobile `112` / Police
`10111` — no single nationwide state ambulance short code) and Southern African spitting-cobra
venom ophthalmia, *Bitis* cytotoxic puff-adder, and paraffin/kerosene invariants.
-/

namespace ToxRules.Namibia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem na_routing_112_and_snakebite_invariants :
    directoryNA.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryNA) ∧
    "10111" ∈ allowedNumberDigits (some directoryNA) ∧
    (triageAmeSnakebite
      { syndrome := .spittingCobraOphthalmia
        wbct20Clotted := none
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).immediateCopiousEyeIrrigation = true ∧
    (triageAmeSnakebite
      { syndrome := .cytotoxic
        wbct20Clotted := none
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true := by
  decide

end ToxRules.Namibia
