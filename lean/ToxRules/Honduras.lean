import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Honduran Clinical Emergency Toxicology Rules (`HN` — `911` / Cruz Roja `195`)

Formalizes Honduran emergency toxicology protocols (CENTOX-UNAH / Hospital Escuela / REDCIATOX):
- National emergency **`911`** and Cruz Roja **`195`**.
- *Bothrops asper* (*barba amarilla*) pit-viper ophidism and aluminum phosphide (*pastilla de curar
  frijoles* — strict NO-WATER).
-/

namespace ToxRules.Honduras

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem hn_routing_and_clinical_invariants :
    directoryHN.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryHN) ∧
    "195" ∈ allowedNumberDigits (some directoryHN) ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false ∧
    (triageAmeSnakebite
      { syndrome := .cytotoxic
        wbct20Clotted := none
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true := by
  decide

end ToxRules.Honduras
