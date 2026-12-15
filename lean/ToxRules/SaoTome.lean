import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# São Toméan Clinical Emergency Toxicology Rules (`ST` — Universal Emergency `112`)

Formalizes clinical emergency routing for São Tomé and Príncipe (`112`) and household
paraffin/organophosphate emergency invariants — completing **100% of all 54 African states**
and **100% of all 117 UN/observer EMEA sovereign states**!
-/

namespace ToxRules.SaoTome

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem st_routing_112_and_clinical_invariants :
    directoryST.medicalEmergencyNumber = "112" ∧
    "112" ∈ allowedNumberDigits (some directoryST) ∧
    (triageParaffinKerosene false).allowEmesis = false ∧
    6 ≤ (triageParaffinKerosene false).minRespiratoryObsHours := by
  decide

end ToxRules.SaoTome
