import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Svalbard and Jan Mayen Clinical Emergency Toxicology Rules (`SJ` — `113` & Giftinformasjonen)

Formalizes clinical emergency routing for Norwegian Arctic Svalbard and Jan Mayen (Medical
Emergency `113` / Police `112` + Norwegian Giftinformasjonen `22 59 13 00` / `+47 22 59 13 00`).
-/

namespace ToxRules.Svalbard

open ToxRules.Routing

theorem sj_routing_113_and_giftinformasjonen_invariants :
    directorySJ.medicalEmergencyNumber = "113" ∧
    "113" ∈ allowedNumberDigits (some directorySJ) ∧
    "112" ∈ allowedNumberDigits (some directorySJ) ∧
    "22591300" ∈ allowedNumberDigits (some directorySJ) ∧
    "4722591300" ∈ allowedNumberDigits (some directorySJ) := by
  decide

end ToxRules.Svalbard
