import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.DoseAssessment
import ToxRules.UK
import ToxRules.Belgium

/-!
# Dutch Clinical Emergency Toxicology Rules (`NL` — NVIC / UMC Utrecht / vergiftigingen.info)

Formalizes clinical emergency toxicology rules for the Netherlands, sourced from:
- **Nationaal Vergiftigingen Informatie Centrum (NVIC, UMC Utrecht)** (`vergiftigingen.info` —
  professionals-only; lay callers route to `huisarts` / `huisartsenpost` or `112`;
  `113 Zelfmoordpreventie` is the 24/7 crisis line, NOT ambulance!).

Modules formalized:
1. **Lay Routing (`huisarts` / `huisartsenpost` vs. `112` vs. clinicians-only NVIC)**.
2. **Staggered / Repeated Paracetamol Low-Threshold NAC & Oral-NAC Charcoal Interaction**.
3. **Button Battery (*knoopcelbatterij*)**: immediate SEH endoscopy, honey forbidden `< 12 m`.
4. **Reuses verified Dutch (`nl`) `"nog"` negation safety from `ToxRules.Belgium`**.
-/

namespace ToxRules.Netherlands

open ToxRules.UK
open ToxRules.Belgium

inductive NlLayTarget where
  | emergency112
  | huisartsOrHuisartsenpost
  deriving DecidableEq, Repr, BEq

def routeNlLayCaller (lifeThreatening : Bool) : Urgency × NlLayTarget :=
  if lifeThreatening then (.emergency, .emergency112)
  else (.urgent, .huisartsOrHuisartsenpost)

theorem nl_lay_routing_never_directs_to_nvic (lt : Bool) :
    Urgency.urgent ≤ (routeNlLayCaller lt).1 ∧
    (lt = true → routeNlLayCaller lt = (.emergency, .emergency112)) ∧
    (lt = false → routeNlLayCaller lt = (.urgent, .huisartsOrHuisartsenpost)) := by
  cases lt <;> decide

structure NlParacetamolEvaluation where
  startNacEarly : Bool
  preferIvNacIfCharcoalGiven : Bool
  deriving DecidableEq, Repr, BEq

/-- NVIC paracetamol rule: start NAC at a low threshold for repeated supratherapeutic
    dosing with elevated transaminases OR levels above Rumack–Matthew; if activated
    charcoal was given (`≤ 1 h`), prefer i.v. NAC because charcoal binds oral NAC. -/
def evaluateNlParacetamol (aboveNomogram : Bool) (repeatedSupratherapeuticWithElevatedLft : Bool)
    (charcoalAdministered : Bool) : NlParacetamolEvaluation :=
  let needNac := aboveNomogram || repeatedSupratherapeuticWithElevatedLft
  { startNacEarly := needNac
    preferIvNacIfCharcoalGiven := needNac && charcoalAdministered }

theorem nl_paracetamol_nac_invariants (nom rep coal : Bool) :
    (rep = true → (evaluateNlParacetamol nom rep coal).startNacEarly = true) ∧
    (nom = true → coal = true → (evaluateNlParacetamol nom rep coal).preferIvNacIfCharcoalGiven = true) := by
  cases nom <;> cases rep <;> cases coal <;> decide

def triageNlButtonBattery (inp : UkButtonBatteryInput) : BeButtonBatteryGuidance :=
  triageBeButtonBattery inp

theorem nl_button_battery_infant_safe (inp : UkButtonBatteryInput) (h : inp.ageMonths < 12) :
    (triageNlButtonBattery inp).urgency = .emergency ∧
    (triageNlButtonBattery inp).allowHoneyEnRoute = false := by
  have hbe := be_button_battery_infant_safe inp h
  exact ⟨hbe.1, hbe.2.2.2⟩

end ToxRules.Netherlands
