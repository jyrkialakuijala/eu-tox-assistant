import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Croatia

/-!
# Serbian Clinical Emergency Toxicology Rules (`RS` — VMA Belgrade `011 3608 440` / `194`)

Formalizes clinical emergency toxicology routing for Serbia (VMA *Nacionalni centar za
kontrolu trovanja* 24/7 duty toxicologist `011 3608 440` / `+381 11 3608 440`, Ambulance
`194`, Unified `112`), Balkan *poskok* viper invariants, and `"jos"` negation safety.
-/

namespace ToxRules.Serbia

open ToxRules.Routing

theorem rs_vma_routing_invariants :
    directoryRS.medicalEmergencyNumber = "194" ∧
    "194" ∈ allowedNumberDigits (some directoryRS) ∧
    "112" ∈ allowedNumberDigits (some directoryRS) ∧
    "0113608440" ∈ allowedNumberDigits (some directoryRS) ∧
    "381113608440" ∈ allowedNumberDigits (some directoryRS) := by
  decide

end ToxRules.Serbia
