import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Fiji

/-!
# Cuban Clinical Emergency Toxicology Rules (`CU` — Ambulance `104` / CENATOX `7260-1230`)

Formalizes Cuban emergency toxicology protocols (CENATOX MINSAP `sld.cu` / WHO):
- Ambulance **`104`** (excluding **`106`** Police and **`105`** Fire!), 24/7 **CENATOX**
  (`7260-1230` / `+53 7260-1230`).
- Caribbean **ciguatera** reef-fish poisoning (heat-stable ciguatoxins — cooking NEVER destroys toxin!).
-/

namespace ToxRules.Cuba

open ToxRules.Routing
open ToxRules.Fiji

theorem cu_routing_104_cenatox_and_ciguatera_invariants :
    directoryCU.medicalEmergencyNumber = "104" ∧
    "104" ∈ allowedNumberDigits (some directoryCU) ∧
    "72601230" ∈ allowedNumberDigits (some directoryCU) ∧
    "106" ∉ directoryCU.emergencyNumbers ∧
    "105" ∉ directoryCU.emergencyNumbers ∧
    (triagePacificCiguatera true).cookingDestroysToxin = false ∧
    (triagePacificCiguatera true).urgency = .emergency := by
  decide

end ToxRules.Cuba
