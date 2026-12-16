import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Australia

/-!
# New Zealand Clinical Emergency Toxicology Rules (`NZ` — `0800 764 766` / Emergency `111`)

Formalizes authoritative New Zealand clinical emergency toxicology rules (`poisons.co.nz` /
National Poisons Centre / TOXINZ):
1. **Routing**: Emergency `111` (contrasted with UK/Gibraltar non-emergency `111`), 24/7
   National Poisons Centre `0800 764 766` (`0800 POISON`), Healthline `0800 611 116`, and
   `1737` mental-health crisis support.
2. **Latrodectism (Katipō *Latrodectus katipo* & Redback *Latrodectus hasseltii*)**:
   - Pressure immobilisation bandage STRICTLY FORBIDDEN (ice pack for local pain relief);
   - Redback Spider Antivenom is cross-effective for severe systemic katipō envenomation.
3. **Tutin / *Coriaria* (Tutu) Toxic Wild Honey & 1080 (Sodium Fluoroacetate)**:
   - Both force `Urgency.emergency`, forbid lay emesis, and mandate hospital neurological /
     cardiac-metabolic monitoring (tutin seizures; 1080 Krebs-cycle inhibition / hypocalcaemia
     / ventricular arrhythmia).
4. **Te Reo Māori (`mi`) Clause-Bounded Negation Safety (`tonu` = "still")** — 66th language!
-/

namespace ToxRules.NewZealand

open ToxRules.Routing
open ToxRules.Australia

/-! ## 1. New Zealand Routing Invariants -/

theorem nz_routing_invariants :
    directoryNZ.medicalEmergencyNumber = "111" ∧
    "111" ∈ allowedNumberDigits (some directoryNZ) ∧
    "0800764766" ∈ allowedNumberDigits (some directoryNZ) ∧
    "0800611116" ∈ allowedNumberDigits (some directoryNZ) ∧
    "1737" ∈ allowedNumberDigits (some directoryNZ) := by
  decide

/-! ## 2. Katipō & Redback Latrodectism Protocol -/

inductive NzLatrodectusSpecies where
  | katipo     -- Native Latrodectus katipo
  | redback    -- Introduced Latrodectus hasseltii
  deriving DecidableEq, Repr, BEq

structure NzLatrodectusGuidance where
  urgency : Urgency
  usePressureImmobilisation : Bool        -- ALWAYS false (worsens severe local pain!)
  applyIcePack : Bool                     -- ALWAYS true for local pain relief
  redbackAntivenomCrossEffective : Bool   -- ALWAYS true for severe/systemic cases
  deriving DecidableEq, Repr, BEq

def triageNzLatrodectus (sp : NzLatrodectusSpecies) (severeSystemic : Bool) : NzLatrodectusGuidance :=
  match sp with
  | .katipo | .redback =>
    { urgency := if severeSystemic then .emergency else .urgent
      usePressureImmobilisation := false
      applyIcePack := true
      redbackAntivenomCrossEffective := true }

theorem nz_latrodectus_invariants (sp : NzLatrodectusSpecies) (sev : Bool) :
    (triageNzLatrodectus sp sev).usePressureImmobilisation = false ∧
    (triageNzLatrodectus sp sev).applyIcePack = true ∧
    (triageNzLatrodectus sp sev).redbackAntivenomCrossEffective = true ∧
    (sev = true → (triageNzLatrodectus sp sev).urgency = .emergency) := by
  cases sp <;> cases sev <;> decide

/-! ## 3. Tutin (Tutu / *Coriaria* Honey) & 1080 (Sodium Fluoroacetate) -/

inductive NzHighRiskToxin where
  | tutinCoriariaHoney    -- Neurotoxin (dizziness, vomiting, delirium, convulsions)
  | sodiumFluoroacetate1080 -- Krebs-cycle inhibitor (lactic acidosis, hypocalcaemia, arrhythmias)
  deriving DecidableEq, Repr, BEq

structure NzHighRiskGuidance where
  urgency : Urgency
  allowLayEmesis : Bool
  requiresHospitalMonitoring : Bool
  seizureAndAirwayReadiness : Bool
  cardiacCalciumMonitoring : Bool
  deriving DecidableEq, Repr, BEq

def triageNzHighRiskToxin (t : NzHighRiskToxin) : NzHighRiskGuidance :=
  match t with
  | .tutinCoriariaHoney =>
    { urgency := .emergency
      allowLayEmesis := false
      requiresHospitalMonitoring := true
      seizureAndAirwayReadiness := true
      cardiacCalciumMonitoring := false }
  | .sodiumFluoroacetate1080 =>
    { urgency := .emergency
      allowLayEmesis := false
      requiresHospitalMonitoring := true
      seizureAndAirwayReadiness := true
      cardiacCalciumMonitoring := true }

theorem nz_tutin_and_1080_invariants (t : NzHighRiskToxin) :
    (triageNzHighRiskToxin t).urgency = .emergency ∧
    (triageNzHighRiskToxin t).allowLayEmesis = false ∧
    (triageNzHighRiskToxin t).requiresHospitalMonitoring = true ∧
    (triageNzHighRiskToxin t).seizureAndAirwayReadiness = true ∧
    (t = .sodiumFluoroacetate1080 → (triageNzHighRiskToxin t).cardiacCalciumMonitoring = true) := by
  cases t <;> decide

/-! ## 4. Te Reo Māori (`mi`) Clause-Bounded Negation Safety (`tonu` = "still") -/

def maoriNegators : List String :=
  [ "kao", "kāo", "kore", "ehara", "kaore", "kāore", "kahore", "kāhore", "kare", "kāre" ]

def checkMaoriNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ maoriNegators then some token else none
  else none

def maoriNegatorInClause (prefixTokens : List String) : Option String :=
  match checkMaoriNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkMaoriNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkMaoriNegatorAt prefixTokens 3

/-- Safety theorem (66th language): Te Reo Māori `"tonu"` ("still") NEVER negates a red flag. -/
theorem maori_tonu_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ maoriNegators) :
    maoriNegatorInClause (xs ++ ["tonu"]) = none := by
  have h1 : checkMaoriNegatorAt (xs ++ ["tonu"]) 1 = none := by
    unfold checkMaoriNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["tonu"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["tonu"])[(xs ++ ["tonu"]).length - 1] = "tonu" := by
      simp [List.getElem_append_right]
    have hnv : "tonu" ∉ maoriNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkMaoriNegatorAt (xs ++ ["tonu"]) d = none := by
    intro d hd
    unfold checkMaoriNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["tonu"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["tonu"])[(xs ++ ["tonu"]).length - d] =
                  xs[(xs ++ ["tonu"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["tonu"]).length - d] ∉ maoriNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [maoriNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem maori_negation_examples :
    maoriNegatorInClause ["e", "ora", "tonu"] = none ∧
    maoriNegatorInClause ["kāore", "ia"] = some "kāore" := by
  decide

end ToxRules.NewZealand
