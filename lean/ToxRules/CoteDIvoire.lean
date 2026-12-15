import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Ivorian Clinical Emergency Toxicology Rules (`CI` — SAMU `185` / Fire `180`)

Formalizes clinical emergency toxicology routing for Côte d'Ivoire (SAMU `185` / Fire `180`,
Francophone West Africa) and WHO AFRO snakebite / paraffin / organophosphate invariants.
-/

namespace ToxRules.CoteDIvoire

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ci_routing_185_and_clinical_invariants :
    directoryCI.medicalEmergencyNumber = "185" ∧
    "185" ∈ allowedNumberDigits (some directoryCI) ∧
    "180" ∈ allowedNumberDigits (some directoryCI) ∧
    (triageParaffinKerosene true).urgency = .emergency ∧
    (triageParaffinKerosene true).allowEmesis = false ∧
    (triageParaffinKerosene true).allowActivatedCharcoal = false := by
  decide

end ToxRules.CoteDIvoire
