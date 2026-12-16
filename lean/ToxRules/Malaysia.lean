import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Malaysian Clinical Emergency Toxicology Rules (`MY` — `999` / Pusat Racun Negara USM)

Formalizes clinical emergency toxicology rules for Malaysia (`999`, USM Pusat Racun Negara
`1-800-88-8099` & `04-657-0099`), *Calloselasma rhodostoma* (Malayan pit viper) 20WBCT
coagulopathy & paraquat oxygen-avoidance (`SpO₂ ≥ 90%`) invariants.
-/

namespace ToxRules.Malaysia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem my_routing_and_clinical_invariants :
    directoryMY.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryMY) ∧
    "1800888099" ∈ allowedNumberDigits (some directoryMY) ∧
    "046570099" ∈ allowedNumberDigits (some directoryMY) ∧
    (triageParaquat 95).allowSupplementalOxygen = false ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).forbidPressureBandage = true := by
  decide

end ToxRules.Malaysia
