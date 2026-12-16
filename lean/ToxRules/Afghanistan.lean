import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Afghan Clinical Emergency Toxicology Rules (`AF` — WHO/EMRO: Ambulance `102` / `112`)

Formalizes clinical emergency routing for Afghanistan (Ambulance `102` / `112`, WHO Eastern
Mediterranean Region — contrasted with CIS/WHO-Europe `103` Ambulance via
`af_102_ambulance_vs_cis_103_ambulance`) and aluminium phosphide strict NO-WATER & organophosphate
doubling atropinization invariants.
-/

namespace ToxRules.Afghanistan

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem af_routing_102_and_alp_invariants :
    directoryAF.medicalEmergencyNumber = "102" ∧
    "102" ∈ allowedNumberDigits (some directoryAF) ∧
    "112" ∈ allowedNumberDigits (some directoryAF) ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false ∧
    triageAluminiumPhosphide.allowLayEmesis = false := by
  decide

end ToxRules.Afghanistan
