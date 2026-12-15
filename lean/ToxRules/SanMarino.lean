import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Sammarinese Clinical Emergency Toxicology Rules (`SM` — `118` / `112`)

Formalizes clinical emergency routing for San Marino (Servizio Sanitario d'Urgenza `118` / `112`).
-/

namespace ToxRules.SanMarino

open ToxRules.Routing

theorem sm_routing_118_invariants :
    directorySM.medicalEmergencyNumber = "118" ∧
    "118" ∈ allowedNumberDigits (some directorySM) ∧
    "112" ∈ allowedNumberDigits (some directorySM) := by
  decide

end ToxRules.SanMarino
