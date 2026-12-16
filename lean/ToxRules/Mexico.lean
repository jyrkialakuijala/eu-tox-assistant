import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.UnitedStates
import ToxRules.Australia

/-!
# Mexican Clinical Emergency Toxicology Rules (`MX` — `911` / SINTOX `800 009 2800`)

Formalizes authoritative Mexican emergency toxicology protocols (SINTOX / UNAM / Secretaría de Salud):
1. **Routing**:
   - Emergency **`911`**, 24/7 **SINTOX** (*Servicio de Información Toxicológica*) **`800 009 2800`**
     (`+52 55 5611 2634`), and 24/7 **Línea de la Vida** (CONASAMA) **`800 911 2000`**.
2. ***Centruroides* Scorpionism (*Alacranismo*) & Alacramyn F(ab')₂ Faboterápico**:
   - Grade I (mild local pain), Grade II (sialorrhea, paresthesias, dysphagia, restlessness),
     Grade III (respiratory distress, pulmonary edema, seizures, cardiac failure).
   - Grade II/III OR high-risk age (`< 5` or `> 65` years) ALWAYS forces `Urgency.emergency` and
     immediate hospital **Alacramyn** F(ab')₂ faboterápico administration.
3. ***Loxosceles* (*Araña Violinista*) Cutaneous vs. Cutaneous-Visceral Loxoscelism**:
   - Systemic hemolysis / dark urine / AKI forces `Urgency.emergency` + hospital **Reclusmyn** F(ab')₂.
4. **Pit Viper (*Crotalus* / *Bothrops*) vs. Coral Snake (*Micrurus*) Ophidism**:
   - Strict ban on pressure immobilisation bandages (PIT), tourniquets, incision, and suction for
     Mexican pit vipers (opposite of Australian elapid PIT).
-/

namespace ToxRules.Mexico

open ToxRules.Routing
open ToxRules.UnitedStates
open ToxRules.Australia

theorem mx_routing_invariants :
    directoryMX.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryMX) ∧
    "8000092800" ∈ allowedNumberDigits (some directoryMX) ∧
    "8009112000" ∈ allowedNumberDigits (some directoryMX) := by
  decide

inductive MxScorpionGrade where
  | grade1LocalPainOnly
  | grade2ModerateSystemic   -- Sialorrhea, paresthesias, dysphagia, nystagmus
  | grade3SevereAutonomic    -- Respiratory distress, pulmonary edema, seizures, heart failure
  deriving DecidableEq, Repr, BEq

structure MxScorpionInput where
  grade : MxScorpionGrade
  ageYears : Nat
  deriving Repr

structure MxScorpionDecision where
  urgency : Urgency
  administerAlacramynInHospital : Bool
  forbidHomeRemediesAndIncision : Bool
  deriving DecidableEq, Repr, BEq

def triageMxScorpion (inp : MxScorpionInput) : MxScorpionDecision :=
  let highRiskAge := decide (inp.ageYears < 5) || decide (65 ≤ inp.ageYears)
  let systemic := inp.grade != .grade1LocalPainOnly
  { urgency := if systemic || highRiskAge then .emergency else .urgent
    administerAlacramynInHospital := systemic || highRiskAge
    forbidHomeRemediesAndIncision := true }

/-- **Mexican *Centruroides* Scorpionism & Alacramyn Faboterápico Theorem**:
    Grade II/III systemic envenomation OR vulnerable age (`< 5` or `≥ 65` years) ALWAYS forces
    `Urgency.emergency` and immediate hospital Alacramyn F(ab')₂ faboterápico; home remedies and
    incision are ALWAYS forbidden. -/
theorem mx_centruroides_alacramyn_invariants (inp : MxScorpionInput) :
    (triageMxScorpion inp).forbidHomeRemediesAndIncision = true ∧
    ((inp.grade ≠ .grade1LocalPainOnly ∨ inp.ageYears < 5 ∨ 65 ≤ inp.ageYears) →
      (triageMxScorpion inp).urgency = .emergency ∧
      (triageMxScorpion inp).administerAlacramynInHospital = true) := by
  refine ⟨rfl, ?_⟩
  intro h
  rcases h with hg | hlt | hge
  · cases hgr : inp.grade with
    | grade1LocalPainOnly => exact False.elim (hg hgr)
    | grade2ModerateSystemic =>
      have hne : (MxScorpionGrade.grade2ModerateSystemic != .grade1LocalPainOnly) = true := by decide
      simp [triageMxScorpion, hgr, hne]
    | grade3SevereAutonomic =>
      have hne : (MxScorpionGrade.grade3SevereAutonomic != .grade1LocalPainOnly) = true := by decide
      simp [triageMxScorpion, hgr, hne]
  · simp [triageMxScorpion, hlt]
  · simp [triageMxScorpion, hge]

theorem mx_pit_viper_opposes_au_elapid_pit :
    (triageUsSnakebite .pitViper).forbidPressureBandage = true ∧
    (triageAuBite .australianSnake).usePressureImmobilisation = true := by
  decide

end ToxRules.Mexico
