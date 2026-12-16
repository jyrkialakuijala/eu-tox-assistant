import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Canada

/-!
# Dominican Republic Clinical Emergency Toxicology Rules (`DO` — `911`)

Formalizes Dominican Republic emergency toxicology protocols (Sistema 911 / MSP):
- National Emergency **`911`**.
- Illicit methanol-adulterated alcohol (*cleren* / *triculí*) outbreaks: immediate emergency
  transfer, fomepizole/ADH blockade, and urgent hemodialysis for visual loss or acidosis.
-/

namespace ToxRules.DominicanRepublic

open ToxRules.Routing
open ToxRules.Canada

theorem do_routing_911_and_cleren_methanol_invariants :
    directoryDO.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryDO) ∧
    (triageCaToxicAlcohol
      { suspectedMethanolOrEthyleneGlycol := true
        hoursOnFomepizole := 0
        severeAcidosisOrVisualOrAki := true }).urgency = .emergency ∧
    (triageCaToxicAlcohol
      { suspectedMethanolOrEthyleneGlycol := true
        hoursOnFomepizole := 0
        severeAcidosisOrVisualOrAki := true }).urgentHemodialysisIndicated = true := by
  decide

end ToxRules.DominicanRepublic
