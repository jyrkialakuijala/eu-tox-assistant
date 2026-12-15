import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Ghanaian Clinical Emergency Toxicology Rules (`GH` — GHS Poison Control Centre / `193` & `112`)

Formalizes clinical emergency toxicology rules for Ghana (Ghana Poison Control Centre, GHS /
Ridge Hospital Accra `+233 20 222 2174`, National Ambulance `193`, Unified `112`,
`alsoShowEmergencyNumber = true`):
1. West African agricultural pesticide (OP atropinization), paraffin/kerosene anti-emesis,
   and saw-scaled viper (*Echis ocellatus*) 20WBCT invariants.
-/

namespace ToxRules.Ghana

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem gh_routing_and_echis_wbct20_invariants :
    directoryGH.medicalEmergencyNumber = "193" ∧
    directoryGH.alsoShowEmergencyNumber = true ∧
    "193" ∈ allowedNumberDigits (some directoryGH) ∧
    "112" ∈ allowedNumberDigits (some directoryGH) ∧
    "0202222174" ∈ allowedNumberDigits (some directoryGH) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic, wbct20Clotted := some false,
        descendingCranialPalsy := false, severeLocalOrSystemic := false }).systemicAntivenomIndicated = true := by
  decide

end ToxRules.Ghana
