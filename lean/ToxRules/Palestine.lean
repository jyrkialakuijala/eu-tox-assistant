import ToxRules.Basic
import ToxRules.Routing
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Palestinian Clinical Emergency Toxicology Rules (`PS` — PRCS `101` / An-Najah PCDIC `1800 500 000`)

Formalizes clinical emergency toxicology routing for Palestine (PRCS Ambulance `101`,
24/7 toll-free An-Najah PCDIC Nablus `1800 500 000` / `+970 9 234 5113`, `najah.edu`,
`who.int`) plus Levantine viper (*Daboia*), scorpion (*Leiurus*), and OP/AlP invariants.
-/

namespace ToxRules.Palestine

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ps_routing_101_and_pcdic_invariants :
    directoryPS.medicalEmergencyNumber = "101" ∧
    "101" ∈ allowedNumberDigits (some directoryPS) ∧
    "1800500000" ∈ allowedNumberDigits (some directoryPS) ∧
    "97092345113" ∈ allowedNumberDigits (some directoryPS) := by
  decide

end ToxRules.Palestine
