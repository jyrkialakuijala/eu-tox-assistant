import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Canada
import ToxRules.NegationCore

/-!
# Haitian Clinical Emergency Toxicology Rules (`HT` — Ambulance `116` / `118`)

Formalizes Haitian emergency toxicology protocols:
1. **Routing**: Ambulance **`116`** / **`118`** (excluding **`114`** Police!).
2. **Methanol-Adulterated *Kléren* (*Clerén*)**: Immediate emergency transfer & ADH blockade.
3. **Haitian Creole Clause-Bounded Negation Safety (Language #85)**:
   - `"toujou"` (`still`) NEVER negates in the 3-token clause window (unlike `"pa"` / `"poko"`).
-/

namespace ToxRules.Haiti

open ToxRules.Routing
open ToxRules.Canada
open ToxRules.NegationCore

def haitianCreoleNegationWords : List String := ["pa", "poko", "okenn", "jamè", "janm"]

theorem haitian_creole_toujou_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ haitianCreoleNegationWords) :
    clauseNegatorIn haitianCreoleNegationWords (xs ++ ["toujou"]) = none :=
  word_outside_negators_never_negates haitianCreoleNegationWords "toujou" (by decide) xs hNoNeg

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
