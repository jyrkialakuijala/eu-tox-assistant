import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Chile
import ToxRules.NegationCore

/-!
# Peruvian Clinical Emergency Toxicology Rules (`PE` — SAMU `106` / CICOTOX `0800-1-3040`)

Formalizes Peruvian emergency toxicology protocols (CICOTOX UNMSM / MINSA SAMU):
1. **Routing**: SAMU Ambulance **`106`** (excluding **`105`** National Police and **`116`** Fire!),
   24/7 **CICOTOX** **`0800-1-3040`** (`080013040`).
2. **Clinical**: *Loxosceles laeta* (*araña casera*) cutaneous-visceral loxoscelism emergency.
3. **Quechua Clause-Bounded Negation Safety (Language #87)**:
   - Continuity enclitic `"raq"` (`still` / `yet`) NEVER negates in the 3-token clause window
     (unlike Quechua `"mana"`, `"ama"`, and fused `"manaraq"`).
-/

namespace ToxRules.Peru

open ToxRules.Routing
open ToxRules.Chile
open ToxRules.NegationCore

def quechuaNegationWords : List String := ["mana", "ama", "manaraq", "manan"]

theorem quechua_raq_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ quechuaNegationWords) :
    clauseNegatorIn quechuaNegationWords (xs ++ ["raq"]) = none :=
  word_outside_negators_never_negates quechuaNegationWords "raq" (by decide) xs hNoNeg

theorem pe_routing_and_clinical_invariants :
    directoryPE.medicalEmergencyNumber = "106" ∧
    "106" ∈ allowedNumberDigits (some directoryPE) ∧
    "080013040" ∈ allowedNumberDigits (some directoryPE) ∧
    "105" ∉ directoryPE.emergencyNumbers ∧
    "116" ∉ directoryPE.emergencyNumbers ∧
    (triageClLoxosceles
      { suspectedArañaDeRincon := true
        darkUrineHematuriaOrJaundice := true
        feverOrSystemicHemolysis := true }).urgency = .emergency := by
  decide

end ToxRules.Peru
