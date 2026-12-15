import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Beninese Clinical Emergency Toxicology Rules (`BJ` — SAMU `112`)

Formalizes clinical emergency routing for Benin (SAMU `112`, ARCEP Benin) and West African
*Echis* hemotoxic snakebite 20WBCT & paraffin/kerosene safety invariants.
-/

namespace ToxRules.Benin

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem bj_routing_112_and_clinical_invariants :
    directoryBJ.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryBJ) ∧
    (triageParaffinKerosene true).allowEmesis = false ∧
    (triageParaffinKerosene true).allowActivatedCharcoal = false := by
  decide

end ToxRules.Benin
