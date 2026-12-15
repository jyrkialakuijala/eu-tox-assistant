import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Zambian Clinical Emergency Toxicology Rules (`ZM` — Ambulance `992` / `991` / `112`)

Formalizes clinical emergency routing for Zambia (Ambulance `992`, `991`, `112`, UTH Lusaka /
hospital ED fallback) and Southern African paraffin/kerosene & WHO AFRO snakebite invariants.
-/

namespace ToxRules.Zambia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem zm_routing_992_and_clinical_invariants :
    directoryZM.medicalEmergencyNumber = "992" ∧
    "992" ∈ allowedNumberDigits (some directoryZM) ∧
    "112" ∈ allowedNumberDigits (some directoryZM) ∧
    (triageParaffinKerosene true).allowEmesis = false ∧
    (triageParaffinKerosene true).allowGastricLavage = false := by
  decide

end ToxRules.Zambia
