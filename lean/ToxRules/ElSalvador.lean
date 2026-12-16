import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Salvadoran Clinical Emergency Toxicology Rules (`SV` — SEM `132` / `911`)

Formalizes Salvadoran emergency toxicology protocols (SEM / MINSAL / REDCIATOX):
- Medical emergency **`132`** (SEM) and unified **`911`**.
- Aluminum phosphide (*pastilla de curar frijol* — strict NO-WATER / phosphine gas hazard) and
  agricultural paraquat/organophosphate emergencies.
-/

namespace ToxRules.ElSalvador

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem sv_routing_and_pesticide_invariants :
    directorySV.medicalEmergencyNumber = "132" ∧
    "132" ∈ allowedNumberDigits (some directorySV) ∧
    "911" ∈ allowedNumberDigits (some directorySV) ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false ∧
    (triageParaquat 95).allowSupplementalOxygen = false := by
  decide

end ToxRules.ElSalvador
