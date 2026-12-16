import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Mongolia

/-!
# Argentine Clinical Emergency Toxicology Rules (`AR` — SAME `107` / Posadas `0800-333-0160`)

Formalizes Argentine emergency toxicology protocols (CNI Hospital Posadas / Ministerio de Salud):
- SAME Medical Emergency **`107`** / **`911`**, 24/7 CNI Hospital Posadas **`0800-333-0160`**.
- *Tityus trivittatus* urban scorpionism (pediatric autonomic storm), *Bothrops* (*yarará*)
  pit-viper ophidism, and winter **carbon monoxide (CO)** high-flow 100% O₂ (opposite of paraquat).
-/

namespace ToxRules.Argentina

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore
open ToxRules.Mongolia

theorem ar_routing_and_clinical_invariants :
    directoryAR.medicalEmergencyNumber = "107" ∧
    "107" ∈ allowedNumberDigits (some directoryAR) ∧
    "08003330160" ∈ allowedNumberDigits (some directoryAR) ∧
    (manageScorpionSting .grade3CardiopulmonaryShock 2).urgency = .emergency ∧
    triageCarbonMonoxide.highFlow100PercentOxygen = true ∧
    triageCarbonMonoxide.trustStandardPulseOximetry = false := by
  decide

end ToxRules.Argentina
