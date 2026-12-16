import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Bruneian Clinical Emergency Toxicology Rules (`BN` — Ambulance `991`)

Formalizes clinical emergency routing for Brunei Darussalam (Ambulance `991`, Police `993`)
and Bornean snakebite / paraquat oxygen-avoidance invariants.
-/

namespace ToxRules.Brunei

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem bn_routing_991_and_clinical_invariants :
    directoryBN.medicalEmergencyNumber = "991" ∧
    "991" ∈ allowedNumberDigits (some directoryBN) ∧
    (triageParaquat 95).allowSupplementalOxygen = false := by
  decide

end ToxRules.Brunei
