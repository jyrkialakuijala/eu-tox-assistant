import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Chilean Clinical Emergency Toxicology Rules (`CL` — SAMU `131` / CITUC `22 635 3800`)

Formalizes Chilean emergency toxicology protocols (CITUC Pontificia Universidad Católica de Chile /
MINSAL):
1. **Routing (Chilean ABC `131`/`132`/`133`)**:
   - SAMU Ambulance **`131`** (excluding **`133`** Carabineros Police and **`132`** Bomberos Fire!).
   - 24/7 **CITUC** **`22 635 3800`** (`+56 2 2635 3800`).
2. ***Loxosceles laeta* (*Araña de Rincón*) Cutaneous vs. Cutaneous-Visceral Loxoscelism**:
   - Hematuria / dark urine, fever, jaundice, or hemolysis within `24–48 h` ALWAYS forces
     `Urgency.emergency` (life-threatening intravascular hemolysis & acute kidney injury).
   - Local cold compress (`ice`) is recommended for cutaneous loxoscelism (inhibits sphingomyelinase D!),
     whereas incision/suction/tourniquets are ALWAYS forbidden.
3. **Southern Chilean Paralytic Shellfish Poisoning (*Marea Roja* — Saxitoxin)**:
   - Heat-stable marine neurotoxin: cooking NEVER destroys saxitoxin!
-/

namespace ToxRules.Chile

open ToxRules.Routing

theorem cl_routing_invariants :
    directoryCL.medicalEmergencyNumber = "131" ∧
    "131" ∈ allowedNumberDigits (some directoryCL) ∧
    "226353800" ∈ allowedNumberDigits (some directoryCL) ∧
    "133" ∉ directoryCL.emergencyNumbers ∧
    "132" ∉ directoryCL.emergencyNumbers := by
  decide

structure ClLoxoscelesInput where
  suspectedArañaDeRincon : Bool
  darkUrineHematuriaOrJaundice : Bool
  feverOrSystemicHemolysis : Bool
  deriving Repr

structure ClLoxoscelesDecision where
  urgency : Urgency
  isCutaneousVisceralEmergency : Bool
  applyLocalColdCompress : Bool
  forbidCutSuckTourniquet : Bool
  deriving DecidableEq, Repr, BEq

def triageClLoxosceles (inp : ClLoxoscelesInput) : ClLoxoscelesDecision :=
  let visceral := inp.suspectedArañaDeRincon &&
                  (inp.darkUrineHematuriaOrJaundice || inp.feverOrSystemicHemolysis)
  { urgency := if visceral then .emergency else .urgent
    isCutaneousVisceralEmergency := visceral
    applyLocalColdCompress := inp.suspectedArañaDeRincon
    forbidCutSuckTourniquet := true }

/-- **Chilean *Loxosceles laeta* (*Araña de Rincón*) Cutaneous-Visceral Safety Theorem**:
    Suspected *Loxosceles* bite with dark urine/hematuria, jaundice, or fever/hemolysis ALWAYS
    forces `Urgency.emergency` and cutaneous-visceral hospital management; incision, suction, and
    tourniquets are ALWAYS forbidden. -/
theorem cl_loxosceles_laeta_invariants (inp : ClLoxoscelesInput) :
    (triageClLoxosceles inp).forbidCutSuckTourniquet = true ∧
    (inp.suspectedArañaDeRincon = true →
      (inp.darkUrineHematuriaOrJaundice = true ∨ inp.feverOrSystemicHemolysis = true) →
      (triageClLoxosceles inp).urgency = .emergency ∧
      (triageClLoxosceles inp).isCutaneousVisceralEmergency = true) := by
  refine ⟨rfl, ?_⟩
  intro hs hv
  rcases hv with h1 | h2
  · simp [triageClLoxosceles, hs, h1]
  · simp [triageClLoxosceles, hs, h2]

end ToxRules.Chile
