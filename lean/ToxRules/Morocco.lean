import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Moroccan Clinical Emergency Toxicology Rules (`MA` — CAPM `0801 000 180` / `sante.gov.ma`)

Formalizes clinical emergency toxicology rules for Morocco (`CAPM 0801 000 180`, direct
`0537 68 64 64`, Ambulance `15` / `150`):
1. **Scorpion Envenomation** (*Androctonus mauretanicus*, *Buthus* — major Moroccan paediatric
   emergency): Grade 2–3 adrenergic storm → prazosin + early antivenom.
2. ***Atractylis gummifera* (*"Addad" / "Chdiga"* — toxic Mediterranean thistle)**:
   severe delayed hypoglycaemia, fulminant hepatorenal failure — NEVER wait for symptoms
   (`ma_atractylis_gummifera_invariants`).
3. **PPD ("Takaout Roumia" / Black Stone Hair Dye)**: mandatory early airway / tracheostomy
   readiness + rhabdomyolysis/AKI monitoring (`ppd_hair_dye_airway_and_renal_invariants`).
4. Reuses verified Maghrebi Arabic `"mazal"` (`ToxRules.Egypt`) and French `"encore"` safety.
-/

namespace ToxRules.Morocco

open ToxRules.AfricaMiddleEastCore

structure MaAtractylisGuidance where
  urgency : Urgency
  waitForSymptoms : Bool
  monitorGlucoseLiverAndRenal : Bool
  savePlantSample : Bool
  deriving DecidableEq, Repr, BEq

def triageMaAtractylisGummifera : MaAtractylisGuidance :=
  { urgency := .emergency
    waitForSymptoms := false
    monitorGlucoseLiverAndRenal := true
    savePlantSample := true }

theorem ma_atractylis_gummifera_invariants :
    triageMaAtractylisGummifera.urgency = .emergency ∧
    triageMaAtractylisGummifera.waitForSymptoms = false ∧
    triageMaAtractylisGummifera.monitorGlucoseLiverAndRenal = true ∧
    triageMaAtractylisGummifera.savePlantSample = true := by
  decide

theorem ma_scorpion_and_ppd_invariants (h : Nat) :
    (manageScorpionSting .grade3CardiopulmonaryShock h).urgency = .emergency ∧
    (manageScorpionSting .grade3CardiopulmonaryShock h).prazosinIndicated = true ∧
    triagePpdHairDye.prepareEarlyAirwayOrTracheostomy = true := by
  simp [manageScorpionSting, triagePpdHairDye]

end ToxRules.Morocco
