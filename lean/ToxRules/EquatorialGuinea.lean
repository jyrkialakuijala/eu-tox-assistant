import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Equatorial Guinea Clinical Emergency Toxicology Rules (`GQ` — `112` / `115`)

Formalizes clinical emergency routing for Equatorial Guinea (`112` / `115`) and Central African
neurotoxic snakebite & paraffin/kerosene safety invariants.
-/

namespace ToxRules.EquatorialGuinea

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem gq_routing_112_and_clinical_invariants :
    directoryGQ.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryGQ) ∧
    "115" ∈ allowedNumberDigits (some directoryGQ) ∧
    (triageParaffinKerosene true).allowEmesis = false := by
  decide

end ToxRules.EquatorialGuinea
