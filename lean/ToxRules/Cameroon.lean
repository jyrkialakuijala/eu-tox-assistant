import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Cameroonian Clinical Emergency Toxicology Rules (`CM` — SAMU `119` / `112`)

Formalizes clinical emergency toxicology routing for Cameroon (SAMU `119` / Mobile `112`,
bilingual French/English) and Central/West African *Echis ocellatus* hemotoxic snakebite
20WBCT, organophosphate atropinization, and paraffin/kerosene invariants.
-/

namespace ToxRules.Cameroon

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem cm_routing_119_and_echis_invariants :
    directoryCM.medicalEmergencyNumber = "119" ∧
    "119" ∈ allowedNumberDigits (some directoryCM) ∧
    "112" ∈ allowedNumberDigits (some directoryCM) ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).systemicAntivenomIndicated = true ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).forbidPressureBandage = true := by
  decide

end ToxRules.Cameroon
