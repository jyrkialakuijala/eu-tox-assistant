import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Algerian Clinical Emergency Toxicology Rules (`DZ` — CAP Bab El Oued `021 97 98 98` / `14`)

Formalizes clinical emergency toxicology rules for Algeria (CAP CHU Bab El Oued, Algiers
`021 97 98 98` / `+213 21 97 98 98`, Protection Civile `14`), including Saharan scorpionism
(*Androctonus australis*) and *Atractylis gummifera* / OP invariants plus Arabic/French safety.
-/

namespace ToxRules.Algeria

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem dz_routing_and_scorpion_invariants :
    directoryDZ.medicalEmergencyNumber = "14" ∧
    "14" ∈ allowedNumberDigits (some directoryDZ) ∧
    "021979898" ∈ allowedNumberDigits (some directoryDZ) ∧
    "21321979898" ∈ allowedNumberDigits (some directoryDZ) ∧
    (manageScorpionSting .grade3CardiopulmonaryShock 1).antivenomIndicated = true := by
  decide

end ToxRules.Algeria
