import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Greece

/-!
# Cypriot Clinical Emergency Toxicology Rules (`CY` — `112` / *Macrovipera lebetina* Protocol)

Formalizes clinical emergency toxicology rules for Cyprus (`112`, Cyprus Samaritans `8000 7773`):
1. **Blunt-nosed viper (*Macrovipera lebetina* / *fina*)**: immediate `112`, keep limb
   still at/below heart, remove rings/watches; STRICT bans on tourniquets & pressure-
   immobilization bandages (contrasting with Australian elapid protocols), incisions,
   suction, ice, alcohol/NSAIDs/aspirin (coagulopathy bleeding risk!), and chasing or
   capturing the snake (`forbidChasingOrCapturingSnake = true`).
2. Reuses verified Greek (`el`) `"akoma"` and English `"still"` negation safety.
-/

namespace ToxRules.Cyprus

structure CyFinaViperFirstAid where
  urgency : Urgency
  forbidTourniquetAndPressureBandage : Bool  -- Contrasts with Australian elapid protocols
  forbidCutSuctionIce : Bool
  forbidNsaidsAspirinAndAlcohol : Bool       -- Hemotoxic/coagulopathy bleeding hazard
  forbidChasingOrCapturingSnake : Bool
  deriving DecidableEq, Repr, BEq

def triageCyFinaViperBite : CyFinaViperFirstAid :=
  { urgency := .emergency
    forbidTourniquetAndPressureBandage := true
    forbidCutSuctionIce := true
    forbidNsaidsAspirinAndAlcohol := true
    forbidChasingOrCapturingSnake := true }

theorem cy_fina_viper_safety_invariants :
    triageCyFinaViperBite.urgency = .emergency ∧
    triageCyFinaViperBite.forbidTourniquetAndPressureBandage = true ∧
    triageCyFinaViperBite.forbidCutSuctionIce = true ∧
    triageCyFinaViperBite.forbidNsaidsAspirinAndAlcohol = true ∧
    triageCyFinaViperBite.forbidChasingOrCapturingSnake = true := by
  decide

end ToxRules.Cyprus
