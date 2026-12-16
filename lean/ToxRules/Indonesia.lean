import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Indonesian Clinical Emergency Toxicology Rules (`ID` — `119` / `112` / BPOM SIKerNas `1500 533`)

Formalizes clinical emergency toxicology rules for Indonesia (`119` / `112`, BPOM SIKerNas
`1500 533`, `pom.go.id`), **adulterated *Oplosan* methanol poisoning** (early alcohol
dehydrogenase blockade — fomepizole/ethanol — & haemodialysis WITHOUT waiting for blindness!),
and *Daboia* / *Bungarus* snakebite invariants.
-/

namespace ToxRules.Indonesia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

structure OplosanMethanolGuidance where
  urgency : Urgency
  waitForVisualLossBeforeAntidote : Bool  -- ALWAYS false (retinal formic acid damage is irreversible!)
  adhBlockadeAndDialysisEval : Bool
  folinicAcidAdjunct : Bool
  deriving DecidableEq, Repr, BEq

def triageOplosanMethanol : OplosanMethanolGuidance :=
  { urgency := .emergency
    waitForVisualLossBeforeAntidote := false
    adhBlockadeAndDialysisEval := true
    folinicAcidAdjunct := true }

theorem id_routing_and_oplosan_methanol_invariants :
    directoryID.medicalEmergencyNumber = "119" ∧
    "119" ∈ allowedNumberDigits (some directoryID) ∧
    "112" ∈ allowedNumberDigits (some directoryID) ∧
    "1500533" ∈ allowedNumberDigits (some directoryID) ∧
    triageOplosanMethanol.urgency = .emergency ∧
    triageOplosanMethanol.waitForVisualLossBeforeAntidote = false ∧
    triageOplosanMethanol.adhBlockadeAndDialysisEval = true := by
  decide

end ToxRules.Indonesia
