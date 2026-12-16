import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Kosovar Clinical Emergency Toxicology Rules (`XK` — Ambulance `194` / `112`)

Formalizes clinical emergency routing for Kosovo (`194` / `112`, hospital ED fallback).
-/

namespace ToxRules.Kosovo

open ToxRules.Routing

theorem xk_routing_194_invariants :
    directoryXK.medicalEmergencyNumber = "194" ∧
    "194" ∈ allowedNumberDigits (some directoryXK) ∧
    "112" ∈ allowedNumberDigits (some directoryXK) := by
  decide

end ToxRules.Kosovo
