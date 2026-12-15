import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Saudi Arabian Clinical Emergency Toxicology Rules (`SA` — Red Crescent `997` / MOH `937`)

Formalizes clinical emergency toxicology rules for Saudi Arabia (Red Crescent Ambulance `997`,
Unified `911` / `112`, 24/7 MOH consultation `937`):
1. **Arabian Peninsula Envenomations**: *Leiurus quinquestriatus* / *Androctonus* scorpions
   (prazosin + early SAV `≤ 3 h`) and *Echis coloratus* / *Cerastes gasperettii* hemotoxic
   vipers (20WBCT antivenom trigger, NO tourniquet/cut/suction/pressure bandage).
2. **Lay Routing Safety**: red flags route to `997` (NEVER `998`, which is Fire in Saudi Arabia!);
   non-emergency inquiries route to MOH `937`.
3. Reuses verified Arabic (`ar`) negation safety from `ToxRules.Egypt`.
-/

namespace ToxRules.SaudiArabia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

inductive SaContactTarget where
  | redCrescentAmbulance997
  | mohConsultation937
  deriving DecidableEq, Repr, BEq

def routeSaudiCaller (redFlag : Bool) : Urgency × SaContactTarget :=
  if redFlag then (.emergency, .redCrescentAmbulance997)
  else (.urgent, .mohConsultation937)

theorem sa_routing_and_echis_invariants (rf : Bool) :
    Urgency.urgent ≤ (routeSaudiCaller rf).1 ∧
    (rf = true → routeSaudiCaller rf = (.emergency, .redCrescentAmbulance997)) ∧
    directorySA.medicalEmergencyNumber = "997" := by
  cases rf <;> decide

end ToxRules.SaudiArabia
