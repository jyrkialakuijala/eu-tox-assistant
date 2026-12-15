import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Mozambican Clinical Emergency Toxicology Rules (`MZ` — Ambulance `198` / `112`)

Formalizes clinical emergency routing for Mozambique (Ambulance `198` / `112`, hospital ED
fallback) and Southern African neurotoxic (*Dendroaspis* / *Naja*) snakebite & paraffin invariants.
-/

namespace ToxRules.Mozambique

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem mz_routing_198_and_snakebite_invariants :
    directoryMZ.medicalEmergencyNumber = "198" ∧
    "198" ∈ allowedNumberDigits (some directoryMZ) ∧
    "112" ∈ allowedNumberDigits (some directoryMZ) ∧
    (triageAmeSnakebite
      { syndrome := .neurotoxic
        wbct20Clotted := none
        descendingCranialPalsy := true
        severeLocalOrSystemic := true }).prepareEarlyAirwaySupport = true := by
  decide

end ToxRules.Mozambique
