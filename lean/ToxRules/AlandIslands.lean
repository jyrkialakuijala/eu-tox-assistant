import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Åland Islands Clinical Emergency Toxicology Rules (`AX` — `112` & HUS Poison Centre)

Formalizes clinical emergency routing for the autonomous Swedish-speaking Åland Islands
(`112`, HUS Myrkytystietokeskus / Giftinformationscentralen `0800 147 111` & `09 471 977`).
-/

namespace ToxRules.AlandIslands

open ToxRules.Routing

theorem ax_routing_112_and_hus_invariants :
    directoryAX.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryAX) ∧
    "0800147111" ∈ allowedNumberDigits (some directoryAX) ∧
    "09471977" ∈ allowedNumberDigits (some directoryAX) ∧
    "3589471977" ∈ allowedNumberDigits (some directoryAX) := by
  decide

end ToxRules.AlandIslands
