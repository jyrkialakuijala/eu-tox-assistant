import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Chile

/-!
# Peruvian Clinical Emergency Toxicology Rules (`PE` — SAMU `106` / CICOTOX `0800-1-3040`)

Formalizes Peruvian emergency toxicology protocols (CICOTOX UNMSM / MINSA SAMU):
1. **Routing**: SAMU Ambulance **`106`** (excluding **`105`** National Police and **`116`** Fire!),
   24/7 **CICOTOX** **`0800-1-3040`** (`080013040`).
2. **Clinical**: *Loxosceles laeta* (*araña casera*) cutaneous-visceral loxoscelism emergency.
3. **Quechua Negation Safety (Language #87)**:
   - Continuity enclitic `"raq"` (`still` / `yet`) is NEVER a standalone negation word (unlike
     Quechua `"mana"`, `"ama"`, and fused `"manaraq"` = `not yet`).
-/

namespace ToxRules.Peru

open ToxRules.Routing
open ToxRules.Chile

def quechuaNegationWords : List String := ["mana", "ama", "manaraq", "manan"]

theorem quechua_raq_never_negates :
    "raq" ∉ quechuaNegationWords ∧
    "mana" ∈ quechuaNegationWords ∧
    "manaraq" ∈ quechuaNegationWords := by
  decide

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
