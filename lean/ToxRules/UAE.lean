import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# United Arab Emirates Clinical Emergency Toxicology Rules (`AE` — National Ambulance `998`)

Formalizes clinical emergency toxicology rules for the UAE (National Ambulance `998`, Police
`999`; Abu Dhabi DoH PDIS `800 424` is professionals-only and excluded from lay allowlists):
1. **Lay Routing Safety**: acute exposures route to National Ambulance `998` (NEVER `997`,
   which is Fire in the UAE, and NEVER the clinicians-only DoH PDIS `800 424`).
2. **Arabian Peninsula Envenomation & Hydrocarbon/OP Safety**: inherits verified WHO/MENATOX
   invariants from `ToxRules.AfricaMiddleEastCore`.
3. Reuses verified Arabic (`ar`) and English (`en`) negation safety.
-/

namespace ToxRules.UAE

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ae_routing_uses_998_and_excludes_clinician_pdis :
    directoryAE.medicalEmergencyNumber = "998" ∧
    "998" ∈ allowedNumberDigits (some directoryAE) ∧
    "999" ∈ allowedNumberDigits (some directoryAE) ∧
    "800424" ∉ allowedNumberDigits (some directoryAE) := by
  decide

end ToxRules.UAE
