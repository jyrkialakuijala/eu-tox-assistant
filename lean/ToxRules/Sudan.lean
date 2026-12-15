import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Sudanese Clinical Emergency Toxicology Rules (`SD` — Emergency `999` / PPD Hair Dye Epicentre)

Formalizes clinical emergency toxicology rules for Sudan (Emergency `999`, hospital ED routing):
1. **PPD (*Paraphenylenediamine* "Black Stone" hair dye)**: Sudan has one of the highest
   reported incidences of acute PPD ingestion — mandatory early airway/tracheostomy readiness
   for cervicofacial angioedema + rhabdomyolysis/myoglobinuria/AKI management.
2. Reuses verified Arabic (`ar`) negation safety from `ToxRules.Egypt`.
-/

namespace ToxRules.Sudan

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem sd_routing_999_and_ppd_airway_invariants :
    directorySD.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directorySD) ∧
    triagePpdHairDye.urgency = .emergency ∧
    triagePpdHairDye.prepareEarlyAirwayOrTracheostomy = true ∧
    triagePpdHairDye.monitorRhabdomyolysisAndAki = true := by
  decide

end ToxRules.Sudan
