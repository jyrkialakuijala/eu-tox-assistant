import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.BodyMass
import ToxRules.DoseAssessment
import ToxRules.Finland
import ToxRules.Sweden
import ToxRules.Norway
import ToxRules.Denmark
import ToxRules.UK
import ToxRules.France
import ToxRules.Italy

/-!
# Spanish Clinical Emergency Toxicology Rules (`ES` — SEUP / SEMES / AEP / FETOC / Red de Antídotos / SIT)

Formalizes the clinical emergency toxicology rules used in Spain, sourced from:
- **Servicio de Información Toxicológica (SIT, INTCF Madrid)** (`91 562 04 20` 24/7 lay
  line, `91 411 26 76` doctors-only excluded), **`112`**, and **Línea `024`** (`sanidad.gob.es`).
- **SEUP** (*Sociedad Española de Urgencias de Pediatría* — *Manual de Intoxicaciones en
  Pediatría*), **AEP** (*Asociación Española de Pediatría*), **SEMES** (*Sociedad Española
  de Medicina de Urgencias y Emergencias*), **FETOC** (*Fundación Española de Toxicología
  Clínica*), **SEMICYUC**, and **Red de Antídotos**.

Modules formalized here:
1. **Spanish Viper Bite (*mordedura de víbora* — *Vipera aspis*, *V. latastei*, *V. seoanei*;
   SEMES / FETOC / Red de Antídotos)**:
   - Grades 0–III: Viperfav® i.v. antivenom indicated IF AND ONLY IF Grade II or Grade III
     (`grade ≥ 2 ↔ viperfavIndicated`).
   - Exact Red de Antídotos Viperfav® protocol: `1` vial = `4 mL` in `100 mL` NaCl 0.9% over
     `1 h` i.v. (weight-independent in children & adults), up to `2` additional infusions
     (`maxTotalVials = 3`, minimum `5 h` interval), followed by `≥ 24 h` post-antivenom
     hospital observation.
   - Strict prohibitions: NO tourniquet (*torniquete*), NO incision, NO suction, NO direct
     ice, NO subcutaneous/local antivenom.
2. **Button Battery (*pila de botón* — SEUP / AEP / MurciaSalud)**:
   - Always `Urgency.emergency` (`112` / Pediatric ED; perforation `< 2 h`).
   - Pre-hospital honey (`10 mL` q10 min, max `6` doses = `60 mL`) ONLY if `age ≥ 12 m`
     (NEVER `< 12 m` infant botulism!), ingestion `< 12 h`, conscious & able to swallow
     without drooling, no honey allergy, never delaying endoscopic extraction.
   - In-hospital **sucralfate** bridge (`1 g / 10 mL` q10 min, max `3` doses = `3 g` total)
     while keeping NPO (*dieta absoluta*) awaiting urgent endoscopy.
   - Extends the cross-European infant-honey theorem to **8 countries**
     (`ES`, `IT`, `FR`, `UK`, `DK`, `NO`, `FI` vs. `SE`).
3. **Wild Mushroom Poisoning (*micetismos* — FETOC / SEMES)**:
   - Long-latency (`> 6 h`) syndromes (*síndrome faloidiano* 8–16 h accounting for 90–95%
     of Spanish mushroom fatalities: *Amanita phalloides/verna/virosa*, *Galerina marginata*,
     *Lepiota brunneoincarnata*; *orellánico*; *giromítrico*) force immediate `Urgency.emergency`
     without waiting for mycological confirmation.
4. **Activated Charcoal (*carbón activado* — SEUP / FETOC / SEMICYUC)**:
   - Pediatric `0.5–1 g/kg` (optimal within `60 min`); adolescent/adult `25–50 g`.
   - Contraindicated in impaired consciousness/convulsions without airway protection,
     GI obstruction/perforation/recent GI surgery, caustics, and hydrocarbons; ineffective
     for alcohols/glycols and heavy metals/cyanide/potassium.
   - **Oral-antidote interaction rule**: charcoal adsorbs oral NAC, so i.v. NAC is
     prioritized when charcoal has been administered in paracetamol overdose.
5. **Paracetamol & Prescott 21 h i.v. NAC (SEUP / AEP / FETOC)**:
   - Acute toxic dose `≥ 150 mg/kg` (adolescent/adult `7–8 g` / Rumack–Matthew `150 µg/mL`
     at `4 h` valid `4–24 h` for single acute known-time ingestion); coagulopathy trigger
     `INR > 1.3` (`13/10`).
   - Classic 3-phase Prescott 21 h i.v. NAC: `150 mg/kg` (1 h) + `50 mg/kg` (4 h) +
     `100 mg/kg` (16 h) = `300 mg/kg` over `21 h`.
6. **Spanish Clause-Bounded Negation Safety (`todavia` / `aun` = "still")**:
   - 9th verified European language: proves `spanish_todavia_never_negates` and
     `spanish_aun_never_negates` (*"todavia esta [inconsciente]"*, *"aun tiene [dificultad
     para respirar]"* stay `emergency`!).
-/

namespace ToxRules.Spain

open ToxRules.DoseAssessment
open ToxRules.Finland
open ToxRules.Sweden
open ToxRules.Norway
open ToxRules.Denmark
open ToxRules.UK
open ToxRules.France
open ToxRules.Italy

/-! ## 1. Spanish Viper Bite (*mordedura de víbora*) & Viperfav® Protocol -/

/-- Clinical grading of Spanish viper envenomation (*Vipera aspis*, *V. latastei*,
    *V. seoanei*), matching SEMES / FETOC / Red de Antídotos. -/
inductive EsViperGrade where
  | grade0DryBite           -- Fang marks only, no oedema or pain ("mordedura seca")
  | grade1MildLocal         -- Intense local pain & oedema strictly around bite, no systemic signs
  | grade2ModerateRegional  -- Progressive limb oedema + equimosis/adenopathy or moderate systemic/lab signs
  | grade3SevereSystemic    -- Extensive oedema beyond limb (trunk/neck/face) or shock/DIC/AKI/neuro
  deriving DecidableEq, Repr, BEq

def EsViperGrade.level : EsViperGrade → Nat
  | .grade0DryBite          => 0
  | .grade1MildLocal        => 1
  | .grade2ModerateRegional => 2
  | .grade3SevereSystemic   => 3

structure EsViperManagement where
  urgency : Urgency
  viperfavIndicated : Bool
  viperfavVialVolumeMl : Nat            -- 4 mL per vial (diluted in 100 mL NaCl 0.9% over 1 h i.v.)
  viperfavMaxTotalVials : Nat           -- 1 initial + up to 2 repeat infusions = 3 max
  viperfavMinRepeatIntervalHours : Nat  -- ≥ 5 h between infusions
  minObsHoursPostAntivenom : Nat        -- ≥ 24 h hospital observation after last antivenom dose
  allowSubcutaneousLocalAntivenom : Bool -- ALWAYS false (increases necrosis & oedema)
  forbidTorniqueteIncisionSuctionIce : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact SEMES / FETOC / Red de Antídotos management from Spanish viper grade. -/
def manageEsViperEnvenomation (g : EsViperGrade) : EsViperManagement :=
  match g with
  | .grade0DryBite =>
    { urgency := .urgent
      viperfavIndicated := false
      viperfavVialVolumeMl := 0
      viperfavMaxTotalVials := 0
      viperfavMinRepeatIntervalHours := 0
      minObsHoursPostAntivenom := 0
      allowSubcutaneousLocalAntivenom := false
      forbidTorniqueteIncisionSuctionIce := true }
  | .grade1MildLocal =>
    { urgency := .urgent
      viperfavIndicated := false
      viperfavVialVolumeMl := 0
      viperfavMaxTotalVials := 0
      viperfavMinRepeatIntervalHours := 0
      minObsHoursPostAntivenom := 0
      allowSubcutaneousLocalAntivenom := false
      forbidTorniqueteIncisionSuctionIce := true }
  | .grade2ModerateRegional | .grade3SevereSystemic =>
    { urgency := .emergency
      viperfavIndicated := true
      viperfavVialVolumeMl := 4
      viperfavMaxTotalVials := 3
      viperfavMinRepeatIntervalHours := 5
      minObsHoursPostAntivenom := 24
      allowSubcutaneousLocalAntivenom := false
      forbidTorniqueteIncisionSuctionIce := true }

/-- **Spanish Viper-Bite & Red de Antídotos Viperfav® Theorem**:
    1. Viperfav® i.v. is indicated IF AND ONLY IF Grade ≥ II (Grades 0 and I receive
       hospital observation without antivenom).
    2. Whenever indicated, exact Red de Antídotos dosing applies (`4 mL` vial in `100 mL`
       saline, max `3` vials with `≥ 5 h` interval, `≥ 24 h` post-antivenom observation).
    3. Subcutaneous/local antivenom, tourniquets, incisions, suction, and direct ice are
       STRICTLY FORBIDDEN across all grades. -/
theorem es_viper_grade_and_viperfav_protocol (g : EsViperGrade) :
    ((manageEsViperEnvenomation g).viperfavIndicated = true ↔ 2 ≤ g.level) ∧
    ((manageEsViperEnvenomation g).viperfavIndicated = true →
      (manageEsViperEnvenomation g).viperfavVialVolumeMl = 4 ∧
      (manageEsViperEnvenomation g).viperfavMaxTotalVials = 3 ∧
      (manageEsViperEnvenomation g).viperfavMinRepeatIntervalHours = 5 ∧
      24 ≤ (manageEsViperEnvenomation g).minObsHoursPostAntivenom) ∧
    (manageEsViperEnvenomation g).allowSubcutaneousLocalAntivenom = false ∧
    (manageEsViperEnvenomation g).forbidTorniqueteIncisionSuctionIce = true ∧
    Urgency.urgent ≤ (manageEsViperEnvenomation g).urgency := by
  cases g <;> decide

/-! ## 2. Button Battery (*pila de botón*) — SEUP / AEP & 8-Country Comparison -/

structure EsButtonBatteryInput where
  ageMonths : Nat
  timeSinceIngestionHours : Nat
  consciousAbleToSwallowNoDrooling : Bool
  noHoneyAllergy : Bool
  honeyImmediatelyAvailable : Bool
  deriving Repr

structure EsButtonBatteryGuidance where
  urgency : Urgency
  esophagealPerforationWindowHours : Nat   -- < 2 h critical window
  allowPreHospitalHoney : Bool
  honeyDoseMl : Nat                        -- 10 mL q10 min
  honeyMaxDoses : Nat                      -- max 6 doses (60 mL)
  hospitalSucralfateDoseG : Nat            -- 1 g / 10 mL q10 min in ED
  hospitalSucralfateMaxDoses : Nat         -- max 3 doses (3 g total)
  keepNpoForEndoscopy : Bool               -- Dieta absoluta once in ED
  delayEndoscopyForHoneyOrSucralfate : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact SEUP / AEP / MurciaSalud Spanish button-battery protocol. -/
def triageEsButtonBattery (inp : EsButtonBatteryInput) : EsButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours < 12) &&
    inp.consciousAbleToSwallowNoDrooling &&
    inp.noHoneyAllergy &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    esophagealPerforationWindowHours := 2
    allowPreHospitalHoney := honeyOk
    honeyDoseMl := if honeyOk then 10 else 0
    honeyMaxDoses := if honeyOk then 6 else 0
    hospitalSucralfateDoseG := 1
    hospitalSucralfateMaxDoses := 3
    keepNpoForEndoscopy := true
    delayEndoscopyForHoneyOrSucralfate := false }

theorem es_button_battery_always_112_and_infant_safe (inp : EsButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triageEsButtonBattery inp).urgency = .emergency ∧
    (triageEsButtonBattery inp).esophagealPerforationWindowHours = 2 ∧
    (triageEsButtonBattery inp).keepNpoForEndoscopy = true ∧
    (triageEsButtonBattery inp).delayEndoscopyForHoneyOrSucralfate = false ∧
    (triageEsButtonBattery inp).allowPreHospitalHoney = false := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  exact ⟨rfl, rfl, rfl, rfl, by simp [triageEsButtonBattery, hnot]⟩

/-- Maximum pre-hospital honey (`≤ 60 mL`) and hospital sucralfate bridge (`3 g`) bounds. -/
theorem es_button_battery_mitigation_caps (inp : EsButtonBatteryInput) :
    (triageEsButtonBattery inp).honeyDoseMl * (triageEsButtonBattery inp).honeyMaxDoses ≤ 60 ∧
    (triageEsButtonBattery inp).hospitalSucralfateDoseG *
      (triageEsButtonBattery inp).hospitalSucralfateMaxDoses = 3 := by
  refine ⟨?_, rfl⟩
  unfold triageEsButtonBattery
  by_cases h : (decide (12 ≤ inp.ageMonths) && decide (inp.timeSinceIngestionHours < 12) &&
      inp.consciousAbleToSwallowNoDrooling && inp.noHoneyAllergy && inp.honeyImmediatelyAvailable) = true
  · simp [h]
  · have hf : (decide (12 ≤ inp.ageMonths) && decide (inp.timeSinceIngestionHours < 12) &&
        inp.consciousAbleToSwallowNoDrooling && inp.noHoneyAllergy && inp.honeyImmediatelyAvailable) = false := by
      cases hval : (decide (12 ≤ inp.ageMonths) && decide (inp.timeSinceIngestionHours < 12) &&
          inp.consciousAbleToSwallowNoDrooling && inp.noHoneyAllergy && inp.honeyImmediatelyAvailable)
      · rfl
      · exact False.elim (h hval)
    simp [hf]

/-- **8-Country European Button-Battery Infant-Honey Theorem
    (`ES`, `IT`, `FR`, `UK`, `DK`, `NO`, `FI`, `SE`)**:
    For a 6-month-old infant 1 h post-ingestion with honey on hand, ALL 8 countries force
    `Urgency.emergency` with zero transport delay; Spain, Italy, France, UK, Denmark,
    Norway, and Finland strictly forbid honey `< 12 m` (infant botulism), while Swedish
    regional guidance permits it. -/
theorem eight_country_button_battery_comparison :
    let esCase : EsButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        consciousAbleToSwallowNoDrooling := true, noHoneyAllergy := true,
        honeyImmediatelyAvailable := true }
    let ukFrItCase : UkButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        fullyConsciousAbleToSwallowNoAirwayDistress := true, honeyImmediatelyAvailable := true }
    let fiSeCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    let noDkCase : NoButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        suspectedEstablishedEsophagealInjury := false,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triageEsButtonBattery esCase).urgency = .emergency ∧
    (triageEsButtonBattery esCase).allowPreHospitalHoney = false ∧
    (triageItButtonBattery ukFrItCase).allowHoneyEnRoute = false ∧
    (triageFrButtonBattery ukFrItCase).allowHoneyEnRoute = false ∧
    (triageUkButtonBattery ukFrItCase).allowHoneyEnRoute = false ∧
    (triageDkButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageNoButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageButtonBattery fiSeCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery fiSeCase).allowHoneyEnRoute = true := by
  decide

/-! ## 3. Wild Mushroom Poisoning (*micetismos*) — FETOC / SEMES 6-Hour Latency Rule -/

structure EsMushroomPresentation where
  hasSymptoms : Bool
  symptomLatencyHours : Nat
  suspectedHepatotoxicOrNephrotoxicSpecies : Bool  -- Amanita phalloides/verna/virosa, Galerina, Lepiota, Cortinarius
  deriving Repr

structure EsMushroomTriage where
  urgency : Urgency
  longLatencyHighLethality : Bool
  initiateSupportWithoutWaitingForMycology : Bool
  monitorTransaminasesInrFactorV : Bool
  deriving DecidableEq, Repr, BEq

/-- FETOC / SEMES wild mushroom latency triage:
    Symptoms starting `> 6 h` after consumption (*latencia larga*) or suspected lethal
    species (*síndrome faloidiano*, *orellánico*, *giromítrico*) force immediate
    `Urgency.emergency` without waiting for mycological confirmation. -/
def triageEsMushroom (p : EsMushroomPresentation) : EsMushroomTriage :=
  let longLat := p.hasSymptoms && decide (6 < p.symptomLatencyHours)
  let highRisk := longLat || p.suspectedHepatotoxicOrNephrotoxicSpecies
  { urgency := if highRisk then .emergency else .urgent
    longLatencyHighLethality := longLat
    initiateSupportWithoutWaitingForMycology := highRisk
    monitorTransaminasesInrFactorV := highRisk }

theorem es_mushroom_long_latency_emergency (p : EsMushroomPresentation)
    (hSym : p.hasSymptoms = true) (hDelay : 6 < p.symptomLatencyHours) :
    (triageEsMushroom p).urgency = .emergency ∧
    (triageEsMushroom p).longLatencyHighLethality = true ∧
    (triageEsMushroom p).initiateSupportWithoutWaitingForMycology = true ∧
    (triageEsMushroom p).monitorTransaminasesInrFactorV = true := by
  simp [triageEsMushroom, hSym, hDelay]

/-! ## 4. Activated Charcoal (*carbón activado*) & Oral-NAC Interaction — SEUP / FETOC -/

inductive EsCharcoalSubstanceClass where
  | adsorbable
  | caustic               -- Ácidos / álcalis fuertes: CONTRAINDICATED
  | hydrocarbon           -- Hidrocarburos: CONTRAINDICATED (aspiration pneumonitis)
  | alcoholMetalOrCyanide -- Alcoholes, glicoles, Fe, Li, Pb, K, CN: INEFFECTIVE
  deriving DecidableEq, Repr, BEq

structure EsCharcoalContext where
  substanceClass : EsCharcoalSubstanceClass
  depressedConsciousnessOrSeizuresUnprotectedAirway : Bool
  giObstructionPerforationOrRecentSurgery : Bool
  timeSinceIngestionMin : Nat
  paracetamolRequiringNac : Bool
  deriving Repr

structure EsCharcoalResult where
  contraindicated : Bool
  ineffective : Bool
  withinOptimalOneHourWindow : Bool
  preferIvNacOverOral : Bool  -- Charcoal adsorbs oral NAC → prioritize i.v. NAC!
  deriving DecidableEq, Repr, BEq

def evaluateEsActivatedCharcoal (ctx : EsCharcoalContext) : EsCharcoalResult :=
  let contra :=
    ctx.depressedConsciousnessOrSeizuresUnprotectedAirway ||
    ctx.giObstructionPerforationOrRecentSurgery ||
    (ctx.substanceClass == .caustic) ||
    (ctx.substanceClass == .hydrocarbon)
  let ineff := ctx.substanceClass == .alcoholMetalOrCyanide
  { contraindicated := contra
    ineffective := ineff
    withinOptimalOneHourWindow := !contra && !ineff && decide (ctx.timeSinceIngestionMin ≤ 60)
    preferIvNacOverOral := !contra && !ineff && ctx.paracetamolRequiringNac }

theorem es_charcoal_safety_and_iv_nac_invariants (ctx : EsCharcoalContext) :
    (ctx.depressedConsciousnessOrSeizuresUnprotectedAirway = true →
      (evaluateEsActivatedCharcoal ctx).contraindicated = true) ∧
    (ctx.giObstructionPerforationOrRecentSurgery = true →
      (evaluateEsActivatedCharcoal ctx).contraindicated = true) ∧
    (ctx.substanceClass = .caustic →
      (evaluateEsActivatedCharcoal ctx).contraindicated = true) ∧
    (ctx.substanceClass = .hydrocarbon →
      (evaluateEsActivatedCharcoal ctx).contraindicated = true) ∧
    ((evaluateEsActivatedCharcoal ctx).contraindicated = false →
      (evaluateEsActivatedCharcoal ctx).ineffective = false →
      ctx.paracetamolRequiringNac = true →
      (evaluateEsActivatedCharcoal ctx).preferIvNacOverOral = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [evaluateEsActivatedCharcoal, h]
  · intro h; simp [evaluateEsActivatedCharcoal, h]
  · intro h
    have hb : (EsCharcoalSubstanceClass.caustic == .caustic) = true := by decide
    simp [evaluateEsActivatedCharcoal, h, hb]
  · intro h
    have hb : (EsCharcoalSubstanceClass.hydrocarbon == .hydrocarbon) = true := by decide
    simp [evaluateEsActivatedCharcoal, h, hb]
  · intro hc hi hp
    simp only [evaluateEsActivatedCharcoal] at hc hi ⊢
    simp [hc, hi, hp]

/-! ## 5. Paracetamol & Prescott 21 h 3-Phase i.v. NAC — SEUP / AEP / FETOC -/

def esParacetamolToxicPerKg  : Q := mgPerKg 150
def esParacetamolNomogram4h  : Q := mgPerL 150       -- 150 µg/mL = 150 mg/L at 4 h
def esCoagulopathyInrTrigger : Q := ⟨13, 10, by omega⟩ -- INR > 1.3 triggers immediate NAC
def esNacPhase1PerKg         : Q := mgPerKg 150      -- 1 h slow infusion
def esNacPhase2PerKg         : Q := mgPerKg 50       -- 4 h infusion
def esNacPhase3PerKg         : Q := mgPerKg 100      -- 16 h infusion
def esNacTotalHours          : Nat := 1 + 4 + 16     -- 21 h Prescott protocol

/-- Exact rational verification of SEUP/AEP paracetamol & Prescott 21 h i.v. NAC:
    - Phase 1 (`150`) + Phase 2 (`50`) + Phase 3 (`100`) = `300 mg/kg` over `21 h`.
    - Matches Italy's 2-bag/3-bag total (`300 mg/kg`) and UK SNAP (`300 mg/kg`).
    - Conservative DACH `140 mg/kg` threshold is `≤` Spain's `150 mg/kg`.
    - Coagulopathy trigger `INR 1.3 > 1.0`. -/
theorem es_paracetamol_and_prescott_21h_nac_exact :
    Q.equiv (esNacPhase1PerKg + esNacPhase2PerKg + esNacPhase3PerKg) (mgPerKg 300) ∧
    esNacTotalHours = 21 ∧
    mgPerKg 140 ≤ esParacetamolToxicPerKg ∧
    (1 : Q) < esCoagulopathyInrTrigger := by
  decide

/-! ## 6. Spanish Clause-Bounded Negation Safety (`todavia` / `aun` = "still") -/

/-- Spanish negators (normalized ASCII). Crucially, `"todavia"` and `"aun"` ("still")
    are NEVER negators! -/
def spanishNegators : List String :=
  [ "no", "nunca", "jamas", "ningun", "ninguno", "ninguna", "sin", "ni" ]

def checkSpanishNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ spanishNegators then some token else none
  else none

def spanishNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSpanishNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSpanishNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSpanishNegatorAt prefixTokens 3

/-- Safety theorem: Spanish `"todavia"` ("still") NEVER negates a red flag. -/
theorem spanish_todavia_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ spanishNegators) :
    spanishNegatorInClause (xs ++ ["todavia"]) = none := by
  have h1 : checkSpanishNegatorAt (xs ++ ["todavia"]) 1 = none := by
    unfold checkSpanishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["todavia"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["todavia"])[(xs ++ ["todavia"]).length - 1] = "todavia" := by
      simp [List.getElem_append_right]
    have hnv : "todavia" ∉ spanishNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSpanishNegatorAt (xs ++ ["todavia"]) d = none := by
    intro d hd
    unfold checkSpanishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["todavia"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["todavia"])[(xs ++ ["todavia"]).length - d] = xs[(xs ++ ["todavia"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["todavia"]).length - d] ∉ spanishNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [spanishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Safety theorem: Spanish `"aun"` ("still") NEVER negates a red flag. -/
theorem spanish_aun_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ spanishNegators) :
    spanishNegatorInClause (xs ++ ["aun"]) = none := by
  have h1 : checkSpanishNegatorAt (xs ++ ["aun"]) 1 = none := by
    unfold checkSpanishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["aun"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["aun"])[(xs ++ ["aun"]).length - 1] = "aun" := by
      simp [List.getElem_append_right]
    have hnv : "aun" ∉ spanishNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSpanishNegatorAt (xs ++ ["aun"]) d = none := by
    intro d hd
    unfold checkSpanishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["aun"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["aun"])[(xs ++ ["aun"]).length - d] = xs[(xs ++ ["aun"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["aun"]).length - d] ∉ spanishNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [spanishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete Spanish adversarial examples (9th European language verified!):
    - `"todavia esta [inconsciente]"` ("is still unconscious") → NOT negated (stays emergency!)
    - `"aun tiene [dificultad para respirar]"` ("still has breathing difficulty") → NOT negated!
    - `"no esta [inconsciente]"` ("is not unconscious") → negated by `"no"` -/
theorem spanish_negation_examples :
    spanishNegatorInClause ["todavia", "esta"] = none ∧
    spanishNegatorInClause ["aun", "tiene"] = none ∧
    spanishNegatorInClause ["no", "esta"] = some "no" := by
  decide

end ToxRules.Spain
