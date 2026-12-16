import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Canada

/-!
# Haitian Clinical Emergency Toxicology Rules (`HT` — Ambulance `116` / `118`)

Formalizes Haitian emergency toxicology protocols:
1. **Routing**: Ambulance **`116`** / **`118`** (excluding **`114`** Police!).
2. **Methanol-Adulterated *Kléren* (*Clerén*)**: Immediate emergency transfer & ADH blockade.
3. **Haitian Creole Negation Safety (Language #85)**:
   - `"toujou"` (`still`) is NEVER a negation marker (unlike Haitian Creole `"pa"` / `"poko"`).
-/

namespace ToxRules.Haiti

open ToxRules.Routing
open ToxRules.Canada

def haitianCreoleNegationWords : List String := ["pa", "poko", "okenn", "jamè", "janm"]

theorem haitian_creole_toujou_never_negates :
    "toujou" ∉ haitianCreoleNegationWords ∧
    "pa" ∈ haitianCreoleNegationWords ∧
    "poko" ∈ haitianCreoleNegationWords := by
  decide

theorem ht_routing_and_cleren_methanol_invariants :
    directoryHT.medicalEmergencyNumber = "116" ∧
    "116" ∈ allowedNumberDigits (some directoryHT) ∧
    "118" ∈ allowedNumberDigits (some directoryHT) ∧
    "114" ∉ directoryHT.emergencyNumbers ∧
    (triageCaToxicAlcohol
      { suspectedMethanolOrEthyleneGlycol := true
        hoursOnFomepizole := 0
        severeAcidosisOrVisualOrAki := true }).urgency = .emergency := by
  decide

end ToxRules.Haiti
