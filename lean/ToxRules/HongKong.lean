import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Hong Kong Clinical Emergency Toxicology Rules (`HK` — `999` / HKPIC Clinicians-Only)

Formalizes clinical emergency toxicology rules for Hong Kong (`999`, HKPIC clinicians-only
boundary) and **Chinese Herbal Aconite (*Chuanwu* / *Caowu* / *Fuzi*, *Aconitum*)**
cardiotoxicity emergency invariants (sodium-channel opener → refractory ventricular arrhythmias
& bidirectional VT).
-/

namespace ToxRules.HongKong

open ToxRules.Routing

theorem hk_routing_999_clinician_pcc_boundary :
    directoryHK.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryHK) ∧
    directoryHK.publicLineAvailable = false ∧
    directoryHK.ifNoPublicLine.isSome = true := by
  decide

structure AconiteHerbalGuidance where
  urgency : Urgency
  continuousEcgAndDefibReadiness : Bool  -- Bidirectional VT / refractory VF
  allowLayEmesis : Bool
  boilingEliminatesRisk : Bool           -- Improperly processed raw/under-boiled aconite stays lethal
  deriving DecidableEq, Repr, BEq

def triageAconiteHerbal : AconiteHerbalGuidance :=
  { urgency := .emergency
    continuousEcgAndDefibReadiness := true
    allowLayEmesis := false
    boilingEliminatesRisk := false }

theorem hk_herbal_aconite_cardiotoxicity_invariants :
    triageAconiteHerbal.urgency = .emergency ∧
    triageAconiteHerbal.continuousEcgAndDefibReadiness = true ∧
    triageAconiteHerbal.allowLayEmesis = false := by
  decide

end ToxRules.HongKong
