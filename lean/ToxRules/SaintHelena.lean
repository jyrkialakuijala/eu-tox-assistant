import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Saint Helena, Ascension & Tristan da Cunha Clinical Emergency Toxicology Rules (`SH` — `911`)

Formalizes clinical emergency routing for Saint Helena (`sainthelena.gov.sh`: **Ambulance `911`**,
Police/Fire/Sea Rescue `999` — contrasted formally with UK `999` via
`sh_911_ambulance_vs_gb_999_ambulance`).
-/

namespace ToxRules.SaintHelena

open ToxRules.Routing

theorem sh_routing_911_invariants :
    directorySH.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directorySH) ∧
    "999" ∈ allowedNumberDigits (some directorySH) := by
  decide

end ToxRules.SaintHelena
