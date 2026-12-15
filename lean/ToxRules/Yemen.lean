import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Yemeni Clinical Emergency Toxicology Rules (`YE` — Ambulance `191` / Aden `195`)

Formalizes clinical emergency routing for Yemen (Ambulance `191` / WHO-EU pre-hospital Aden `195`,
hospital ED fallback) and Arabian Peninsula organophosphate / aluminium phosphide strict NO-WATER
invariants.
-/

namespace ToxRules.Yemen

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ye_routing_191_and_alp_invariants :
    directoryYE.medicalEmergencyNumber = "191" ∧
    "191" ∈ allowedNumberDigits (some directoryYE) ∧
    "195" ∈ allowedNumberDigits (some directoryYE) ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false ∧
    triageAluminiumPhosphide.rescuerVentilationAndPpeRequired = true := by
  decide

end ToxRules.Yemen
