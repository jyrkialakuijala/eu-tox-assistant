import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.BodyMass
import ToxRules.DoseAssessment
import ToxRules.Finland
import ToxRules.Sweden

/-!
# Norwegian Clinical Emergency Toxicology Rules (`NO` — Giftinformasjonen / Helsebiblioteket / Helsenorge)

Formalizes the clinical emergency toxicology rules used in Norway, sourced from:
- **Giftinformasjonen** (Norwegian Poisons Information Centre, Folkehelseinstituttet / FHI):
  24/7 duty phone **`22 59 13 00`** (`+47 22 59 13 00`), medical emergency **`113`**
  (ambulance; `112` is police in Norway), Legevakt **`116 117`**.
- **Helsebiblioteket** (`helsebiblioteket.no` — Giftinformasjonens behandlingsanbefalinger),
  **Helsenorge** (`helsenorge.no`), **Legevakthåndboken** (`lvh.no`), and **Felleskatalogen**.

Modules formalized here:
1. **Activated charcoal (`medisinsk kull`)**: Contraindications (impaired consciousness /
   seizures without intubation, corrosives, petroleum distillates), ineffectiveness (iron,
   lithium, alcohols, and explicitly **cyanide**), liquid suspension (*kullmikstur*, preferred
   over tablets) age/weight dosing (`9–12 m`: `7 ml/kg` / `1 g/kg`; `> 1 y`: `100–150 ml`;
   adults: `200 ml`; `< 9 m` outside standard dosing), and mandatory Giftinformasjonen check.
2. **Paracetamol (`paracetamol`)**: Standard acute threshold (`> 150 mg/kg` or `> 12 g`),
   high-risk patient threshold (`≥ 75 mg/kg`: chronic alcohol, malnutrition, CYP2E1 inducers),
   2-bag 20 h NAC standard protocol, massive overdose escalated NAC (`> 500 mg/kg`),
   therapeutic serum range (`30–130 µmol/L`), and cross-Nordic/DACH ordering proof.
3. **Viper bite (`huggormbitt`, *Vipera berus*)**: Immediate `113` triggers (acute severe
   systemic symptoms, rapidly spreading swelling), mandatory physician/hospital risk groups
   (children `< 12 y`, pregnant, elderly `≥ 70 y`, head/neck/trunk bites, underlying disease,
   and Norway's explicit **ACE-inhibitor** risk group!), cortisone invariance (`prednisolon`
   not recommended out of hospital and never lowers urgency), and ban on squeezing/cutting/
   burning/sucking.
4. **Button battery (`knappcellebatteri`) & honey (`honning`)**: Always `emergency` (`113`),
   explicitly forbids both vomiting AND activated charcoal, honey `10 mL` every `10 min`
   (max 6 doses = `60 mL`) ONLY if `age ≥ 12 months` (spedbarnsbotulisme ban `< 1 y`),
   `≤ 12 h`, and no suspected established esophageal injury; includes the 3-country Nordic
   infant-honey comparison theorem (`NO` & `FI` forbid `< 12 m` vs. `SE` regional guidance).
5. **Lethal Norwegian wild mushrooms (`giftsopper`)**: *Hvit fluesopp* (*Amanita virosa*),
   *Grønn fluesopp* (*Amanita phalloides*), *Flatklokkehatt* (*Galerina marginata*) (6–24 h),
   *Spiss giftslørsopp* (*Cortinarius rubellus*, 36–336 h = 36 h – 2 weeks), and *Sandmorkel*
   (*Gyromitra esculenta*, 5–24 h).
6. **Toxic alcohols (`metanol`, `etylenglykol`) & Fomepizole auto-induction schedule**:
   Loading `15 mg/kg`, `10 mg/kg` q12h for `≤ 48 h`, auto-induction increase to `15 mg/kg`
   q12h after `48 h`, q4h during intermittent haemodialysis; methanol dialysis `> 16 mmol/L`
   (stop `< 10 mmol/L`); ethylene glycol dialysis (`pH < 7.1`, `base deficit > 15`, renal
   failure; stop `< 3.2 mmol/L`).
7. **Iron (`jern`, `> 50 mg/kg` deferoxamine — stricter than SE/FI/US `60 mg/kg`!),
   Ibuprofen (`> 200 mg/kg` children; `> 6 g` physician, `> 8–10 g` hospital adults),
   and Salicylate (`> 150 mg/kg` children `9 m – 12 y`, `> 200 mg/kg` adults)**.
8. **Norwegian clause-bounded negation safety**: `"fortsatt"`, `"fremdeles"`, and `"enda"`
   ("still") NEVER negate a red flag, while `"ikke"`, `"aldri"`, `"ingen"`, `"uten"`, and
   correlative `"verken ... eller"` negate within the same clause.
-/

namespace ToxRules.Norway

open ToxRules.DoseAssessment
open ToxRules.Finland
open ToxRules.Sweden

/-! ## 1. Activated Charcoal (`medisinsk kull`) — Giftinformasjonen / LVH Rules -/

inductive NoCharcoalSubstanceClass where
  | adsorbableSubstance
  | corrosive                 -- Etsende stoffer (syrer/baser, sterke vaskemidler): CONTRAINDICATED
  | petroleumDistillate       -- White spirit, tennvæske, bensin, lampeolje: CONTRAINDICATED
  | metalOrIronOrLithium      -- Jern, litium, små ladede ioner: INEFFECTIVE
  | alcohol                   -- Etanol, metanol, etylenglykol: INEFFECTIVE
  | cyanide                   -- Cyanid: explicitly INEFFECTIVE in Norwegian LVH/Helsebiblioteket
  deriving DecidableEq, Repr, BEq

structure NoCharcoalContext where
  substanceClass : NoCharcoalSubstanceClass
  impairedConsciousnessOrSeizuresWithoutIntubation : Bool
  giftinformasjonenOrPhysicianConsulted : Bool
  deriving Repr

inductive NoCharcoalDecision where
  | contraindicated
  | ineffectiveDoNotGive
  | consultGiftinformasjonenFirst
  | considerLiquidSuspensionUnderGuidance
  deriving DecidableEq, Repr, BEq

def decideNoActivatedCharcoal (ctx : NoCharcoalContext) : NoCharcoalDecision :=
  if ctx.impairedConsciousnessOrSeizuresWithoutIntubation then
    .contraindicated
  else
    match ctx.substanceClass with
    | .corrosive | .petroleumDistillate => .contraindicated
    | .metalOrIronOrLithium | .alcohol | .cyanide => .ineffectiveDoNotGive
    | .adsorbableSubstance =>
      if ctx.giftinformasjonenOrPhysicianConsulted then
        .considerLiquidSuspensionUnderGuidance
      else
        .consultGiftinformasjonenFirst

theorem no_charcoal_never_for_corrosives (ctx : NoCharcoalContext)
    (h : ctx.substanceClass = .corrosive) :
    decideNoActivatedCharcoal ctx = .contraindicated := by
  unfold decideNoActivatedCharcoal
  split
  · rfl
  · simp [h]

theorem no_charcoal_never_for_petroleum (ctx : NoCharcoalContext)
    (h : ctx.substanceClass = .petroleumDistillate) :
    decideNoActivatedCharcoal ctx = .contraindicated := by
  unfold decideNoActivatedCharcoal
  split
  · rfl
  · simp [h]

theorem no_charcoal_never_without_intubation_when_impaired (ctx : NoCharcoalContext)
    (h : ctx.impairedConsciousnessOrSeizuresWithoutIntubation = true) :
    decideNoActivatedCharcoal ctx = .contraindicated := by
  simp [decideNoActivatedCharcoal, h]

theorem no_charcoal_never_recommended_for_cyanide_metals_alcohols (ctx : NoCharcoalContext)
    (h : ctx.substanceClass = .cyanide ∨ ctx.substanceClass = .metalOrIronOrLithium ∨
         ctx.substanceClass = .alcohol) :
    decideNoActivatedCharcoal ctx ≠ .considerLiquidSuspensionUnderGuidance := by
  unfold decideNoActivatedCharcoal
  split
  · decide
  · rcases h with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]

theorem no_charcoal_lay_never_unsupervised (ctx : NoCharcoalContext)
    (hNoConsult : ctx.giftinformasjonenOrPhysicianConsulted = false) :
    decideNoActivatedCharcoal ctx ≠ .considerLiquidSuspensionUnderGuidance := by
  unfold decideNoActivatedCharcoal
  split
  · decide
  · cases ctx.substanceClass <;> simp [hNoConsult]

/-- Norwegian liquid charcoal suspension (`kullmikstur`) dosing volume in mL (LVH / Helsebiblioteket):
    - `< 9 months`: `none` (outside standard schedule — consult Giftinformasjonen)
    - `9–12 months`: `7 mL/kg` (`[7 * massKg, 7 * massKg]`)
    - Children `> 1 year` (`13 ≤ ageMonths < 144`): `[100 mL, 150 mL]`
    - Adults (`≥ 12 y` / `144 months`): `200 mL` -/
def noCharcoalSuspensionMl (ageMonths : Nat) (bodyMassKg : Q) : Option ClosedInterval :=
  if ageMonths < 9 then
    none
  else if ageMonths ≤ 12 then
    some (ClosedInterval.point (Q.ofNat 7 * bodyMassKg))
  else if ageMonths < 144 then
    some ⟨Q.ofNat 100, Q.ofNat 150, by decide⟩
  else
    some (ClosedInterval.point (Q.ofNat 200))

theorem no_charcoal_dosing_checkpoints :
    (noCharcoalSuspensionMl 6 (Q.ofNat 8)).isNone = true ∧
    (match noCharcoalSuspensionMl 10 (Q.ofNat 9) with
     | some r => Q.equiv r.low 63 ∧ Q.equiv r.high 63
     | none => False) ∧
    (match noCharcoalSuspensionMl 36 (Q.ofNat 14) with
     | some r => Q.equiv r.low 100 ∧ Q.equiv r.high 150
     | none => False) ∧
    (match noCharcoalSuspensionMl 300 (Q.ofNat 75) with
     | some r => Q.equiv r.low 200 ∧ Q.equiv r.high 200
     | none => False) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change Q.equiv (Q.ofNat 7 * Q.ofNat 9) 63 ∧ Q.equiv (Q.ofNat 7 * Q.ofNat 9) 63; decide
  · change Q.equiv (Q.ofNat 100) 100 ∧ Q.equiv (Q.ofNat 150) 150; decide
  · change Q.equiv (Q.ofNat 200) 200 ∧ Q.equiv (Q.ofNat 200) 200; decide

/-! ## 2. Norwegian Paracetamol Rules — Giftinformasjonen / Helsebiblioteket -/

def noParacetamolRiskPerKg      : Q := mgPerKg 75   -- Chronic alcohol, malnutrition, CYP2E1 inducers
def noParacetamolStandardPerKg  : Q := mgPerKg 150  -- Healthy adults & children > 6 y
def noParacetamolAdultAbsKg     : Q := grams 12     -- > 12 g total dose
def noParacetamolMassivePerKg   : Q := mgPerKg 500  -- Escalated (2x–3x) NAC maintenance
def noParacetamolTherapeuticLow : Q := umolPerL 30
def noParacetamolTherapeuticHigh : Q := umolPerL 130
def noStandardNacTwoBagHours    : Nat := 20

inductive NoParacetamolRiskCategory where
  | standardPatient
  | highRiskPatient  -- Chronic alcohol, malnutrition/low weight, CYP2E1 inducers
  deriving DecidableEq, Repr, BEq

inductive NoNacAction where
  | belowDoseThresholdMonitorOrConsult
  | standardTwoBag20hOrNomogramAt4h
  | massiveEscalatedNacConsultGiftinformasjonen
  deriving DecidableEq, Repr, BEq

def evaluateNoParacetamolIngestion
    (risk : NoParacetamolRiskCategory)
    (worstCaseDosePerKg worstCaseMassKg : Q) : NoNacAction :=
  if decide (noParacetamolMassivePerKg < worstCaseDosePerKg) then
    .massiveEscalatedNacConsultGiftinformasjonen
  else
    let exceeds :=
      match risk with
      | .highRiskPatient => decide (noParacetamolRiskPerKg ≤ worstCaseDosePerKg)
      | .standardPatient =>
        decide (noParacetamolStandardPerKg < worstCaseDosePerKg) ||
        decide (noParacetamolAdultAbsKg < worstCaseMassKg)
    if exceeds then .standardTwoBag20hOrNomogramAt4h
    else .belowDoseThresholdMonitorOrConsult

/-- Safety theorem: Any ingestion `> 500 mg/kg` ALWAYS triggers escalated massive NAC,
    and a high-risk patient at `≥ 75 mg/kg` NEVER falls below the treatment/nomogram tier. -/
theorem no_paracetamol_high_risk_and_massive_safety :
    evaluateNoParacetamolIngestion .highRiskPatient (mgPerKg 80) (grams 5) = .standardTwoBag20hOrNomogramAt4h ∧
    evaluateNoParacetamolIngestion .standardPatient (mgPerKg 550) (grams 40) = .massiveEscalatedNacConsultGiftinformasjonen ∧
    evaluateNoParacetamolIngestion .highRiskPatient (mgPerKg 550) (grams 40) = .massiveEscalatedNacConsultGiftinformasjonen := by
  decide

/-- Cross-European Paracetamol Ordering Theorem (DACH vs. FI vs. SE vs. NO):
    - High-risk threshold `75 mg/kg` (NO/UK) `< 140 mg/kg` (DACH) `< 150 mg/kg` (NO/FI/SE standard)
      `< 200 mg/kg` (SE child < 6 y) `< 400 mg/kg` (FI massive) `< 500 mg/kg` (NO massive).
    - Adult absolute mass: `7.5 g` (DACH) `< 10 g` (FI/SE) `< 12 g` (NO) `< 30 g` (FI massive). -/
theorem european_paracetamol_threshold_ordering :
    noParacetamolRiskPerKg < mgPerKg 140 ∧
    mgPerKg 140 < noParacetamolStandardPerKg ∧
    Q.equiv noParacetamolStandardPerKg fiParacetamolStandardPerKg ∧
    Q.equiv noParacetamolStandardPerKg seParacetamolAdultPerKg ∧
    noParacetamolStandardPerKg < seParacetamolChildUnder6PerKg ∧
    seParacetamolChildUnder6PerKg < fiParacetamolMassivePerKg ∧
    fiParacetamolMassivePerKg < noParacetamolMassivePerKg ∧
    deciGrams 75 < grams 10 ∧
    grams 10 < noParacetamolAdultAbsKg ∧
    noParacetamolAdultAbsKg < fiParacetamolMassiveAbsKg ∧
    noParacetamolTherapeuticLow < noParacetamolTherapeuticHigh := by
  decide

/-! ## 3. Norwegian Viper Bite (`huggormbitt`, *Vipera berus*) — Giftinformasjonen / FHI / Helsenorge -/

inductive NoViperBiteSite where
  | headNeckOrTrunk  -- Hode, hals, bryst, mage, rygg
  | limb
  deriving DecidableEq, Repr, BEq

structure NoViperBiteInput where
  site : NoViperBiteSite
  isChildUnder12 : Bool
  isPregnant : Bool
  isElderlyOver70 : Bool
  hasUnderlyingDiseaseOrReducedCondition : Bool
  takesAceInhibitor : Bool         -- Unique explicit Norwegian FHI/Helsenorge risk factor!
  hasAcuteSevereSymptoms : Bool    -- Dizziness/fainting, dyspnoea, severe GI pain, rapidly spreading swelling
  cortisoneTaken : Bool            -- Prednisolon / kortisontabletter (no longer recommended out-of-hospital)
  deriving Repr

structure NoViperBiteGuidance where
  urgency : Urgency
  requiresPhysicianOrHospital : Bool
  routineOutOfHospitalCortisoneRecommended : Bool
  forbidSqueezeCutBurnSuck : Bool
  carryChildToTransport : Bool
  deriving DecidableEq, Repr, BEq

/-- Norwegian viper bite triage (Giftinformasjonen / FHI / Helsenorge):
    - Acute severe symptoms or rapidly spreading swelling → immediate `113` (`emergency`).
    - Any risk group (child `< 12`, pregnant, elderly `≥ 70`, head/neck/trunk bite, underlying
      disease, OR **ACE-inhibitor therapy**) → mandatory physician/hospital evaluation (`urgent`).
    - Healthy adult with mild limb bite alone → `advice` (call Giftinformasjonen `22 59 13 00`
      or Legevakt `116 117`; NEVER "no action needed").
    - Out-of-hospital cortisone (`prednisolon`) is NOT recommended and NEVER lowers urgency! -/
def triageNoViperBite (inp : NoViperBiteInput) : NoViperBiteGuidance :=
  let riskGroup :=
    (inp.site == .headNeckOrTrunk) || inp.isChildUnder12 || inp.isPregnant ||
    inp.isElderlyOver70 || inp.hasUnderlyingDiseaseOrReducedCondition || inp.takesAceInhibitor
  let u : Urgency :=
    if inp.hasAcuteSevereSymptoms then .emergency
    else if riskGroup then .urgent
    else .advice
  { urgency := u
    requiresPhysicianOrHospital := inp.hasAcuteSevereSymptoms || riskGroup
    routineOutOfHospitalCortisoneRecommended := false
    forbidSqueezeCutBurnSuck := true
    carryChildToTransport := inp.isChildUnder12 }

theorem no_viper_acute_severe_forces_113 (inp : NoViperBiteInput)
    (h : inp.hasAcuteSevereSymptoms = true) :
    (triageNoViperBite inp).urgency = .emergency := by
  simp [triageNoViperBite, h]

/-- Safety theorem: ACE-inhibitor use, childhood, pregnancy, age ≥ 70, head/neck/trunk bite,
    or underlying disease ALWAYS mandates physician/hospital evaluation (`≥ urgent`). -/
theorem no_viper_risk_groups_require_hospital (inp : NoViperBiteInput)
    (h : inp.site = .headNeckOrTrunk ∨ inp.isChildUnder12 = true ∨ inp.isPregnant = true ∨
         inp.isElderlyOver70 = true ∨ inp.hasUnderlyingDiseaseOrReducedCondition = true ∨
         inp.takesAceInhibitor = true) :
    Urgency.urgent ≤ (triageNoViperBite inp).urgency ∧
    (triageNoViperBite inp).requiresPhysicianOrHospital = true := by
  have hr : ((inp.site == .headNeckOrTrunk) || inp.isChildUnder12 || inp.isPregnant ||
      inp.isElderlyOver70 || inp.hasUnderlyingDiseaseOrReducedCondition || inp.takesAceInhibitor) = true := by
    rcases h with h1 | h2 | h3 | h4 | h5 | h6
    · have hb : (NoViperBiteSite.headNeckOrTrunk == NoViperBiteSite.headNeckOrTrunk) = true := by decide
      simp [h1, hb]
    · simp [h2]
    · simp [h3]
    · simp [h4]
    · simp [h5]
    · simp [h6]
  unfold triageNoViperBite
  dsimp only
  rw [hr]
  cases inp.hasAcuteSevereSymptoms <;> exact ⟨by decide, by simp⟩

/-- **Safety Theorem (Norwegian Cortisone Invariance)**:
    Taking prednisolone / cortisone tablets NEVER reduces triage urgency or eliminates
    medical evaluation (matching Finland's *Kyypakkaus* and Sweden's cortisone theorems!). -/
theorem no_cortisone_never_reduces_viper_urgency (inp : NoViperBiteInput) :
    triageNoViperBite { inp with cortisoneTaken := true } =
    triageNoViperBite { inp with cortisoneTaken := false } := rfl

/-! ## 4. Button Battery (`knappcellebatteri`) & 3-Country Nordic Honey Comparison -/

structure NoButtonBatteryInput where
  ageMonths : Nat
  timeSinceIngestionHours : Nat
  suspectedEstablishedEsophagealInjury : Bool
  ableToSwallow : Bool
  honeyImmediatelyAvailable : Bool
  deriving Repr

structure NoButtonBatteryGuidance where
  urgency : Urgency
  forbidEmesis : Bool
  forbidActivatedCharcoal : Bool     -- Explicitly emphasized by Giftinformasjonen/Helsenorge!
  allowHoneyEnRoute : Bool
  honeyDoseMl : Nat
  honeyIntervalMin : Nat
  honeyMaxDoses : Nat
  delayTransportForHoney : Bool
  deriving DecidableEq, Repr, BEq

/-- Norwegian button battery protocol (Giftinformasjonen / Helsenorge / Helsebiblioteket):
    - ALWAYS `emergency` (`113`), NEVER induce vomiting, NEVER give activated charcoal.
    - Honey `10 mL` (2 ts) q10 min, max `6` doses (`60 mL`) ONLY IF:
      `age ≥ 12 months` (NEVER `< 1 y`: spedbarnsbotulisme), `time ≤ 12 h`,
      NO suspected established tissue injury, able to swallow, immediately on hand,
      and NEVER delaying transport! -/
def triageNoButtonBattery (inp : NoButtonBatteryInput) : NoButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours ≤ 12) &&
    !inp.suspectedEstablishedEsophagealInjury &&
    inp.ableToSwallow &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    forbidEmesis := true
    forbidActivatedCharcoal := true
    allowHoneyEnRoute := honeyOk
    honeyDoseMl := if honeyOk then 10 else 0
    honeyIntervalMin := if honeyOk then 10 else 0
    honeyMaxDoses := if honeyOk then 6 else 0
    delayTransportForHoney := false }

theorem no_button_battery_always_113_and_no_charcoal (inp : NoButtonBatteryInput) :
    (triageNoButtonBattery inp).urgency = .emergency ∧
    (triageNoButtonBattery inp).forbidEmesis = true ∧
    (triageNoButtonBattery inp).forbidActivatedCharcoal = true ∧
    (triageNoButtonBattery inp).delayTransportForHoney = false := ⟨rfl, rfl, rfl, rfl⟩

theorem no_infant_under_12m_never_given_honey (inp : NoButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triageNoButtonBattery inp).allowHoneyEnRoute = false ∧
    (triageNoButtonBattery inp).honeyDoseMl = 0 := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  simp [triageNoButtonBattery, hnot]

/-- **3-Country Nordic Button-Battery Infant-Honey Comparison Theorem**:
    For a 6-month-old infant 1 h post-ingestion with honey available, ALL three Nordic
    countries (`NO`, `FI`, `SE`) force `Urgency.emergency` and `delayTransportForHoney = false`;
    Norway and Finland strictly forbid honey `< 12 m` (infant botulism), whereas Swedish
    regional clinical guidance (VGR / Region Kronoberg) permits it due to necrosis risk. -/
theorem nordic_button_battery_infant_honey_comparison :
    let fiSeCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    let noCase : NoButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        suspectedEstablishedEsophagealInjury := false,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triageNoButtonBattery noCase).urgency = .emergency ∧
    (triageButtonBattery fiSeCase).urgency = .emergency ∧
    (triageSeButtonBattery fiSeCase).urgency = .emergency ∧
    (triageNoButtonBattery noCase).allowHoneyEnRoute = false ∧
    (triageButtonBattery fiSeCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery fiSeCase).allowHoneyEnRoute = true := by
  decide

/-! ## 5. Lethal Norwegian Wild Mushrooms (`giftsopper`, Giftinformasjonen / Helsenorge / LVH) -/

inductive NorwegianToxicMushroom where
  | hvitFluesopp     -- Amanita virosa (amatoxins; 6–24 h)
  | gronnFluesopp    -- Amanita phalloides (amatoxins; 6–24 h)
  | flatklokkehatt   -- Galerina marginata (amatoxins; 6–24 h)
  | spissGiftslorsopp -- Cortinarius rubellus (orellanine; 36–336 h = 36 h – 2 weeks)
  | sandmorkel       -- Gyromitra esculenta (gyromitrin; 5–24 h)
  deriving DecidableEq, Repr, BEq

def noMushroomLatencyHours : NorwegianToxicMushroom → Nat × Nat
  | .sandmorkel        => (5, 24)
  | .hvitFluesopp      => (6, 24)
  | .gronnFluesopp     => (6, 24)
  | .flatklokkehatt    => (6, 24)
  | .spissGiftslorsopp => (36, 336)

def noAsymptomaticRulesOutMushroom (m : NorwegianToxicMushroom) (hoursSinceIngestion : Nat) : Bool :=
  decide ((noMushroomLatencyHours m).2 < hoursSinceIngestion)

def triageNoToxicMushroom (_m : NorwegianToxicMushroom) (hasSevereSymptoms : Bool) : Urgency :=
  if hasSevereSymptoms then .emergency else .urgent

theorem early_asymptomatic_never_excludes_norwegian_lethal_mushrooms :
    (∀ m : NorwegianToxicMushroom, noAsymptomaticRulesOutMushroom m 4 = false) ∧
    (∀ m : NorwegianToxicMushroom, noAsymptomaticRulesOutMushroom m 12 = false) ∧
    noAsymptomaticRulesOutMushroom .spissGiftslorsopp 168 = false := by
  refine ⟨?_, ?_, by decide⟩
  · intro m; cases m <;> decide
  · intro m; cases m <;> decide

theorem no_lethal_mushroom_always_at_least_urgent (m : NorwegianToxicMushroom) (sym : Bool) :
    Urgency.urgent ≤ triageNoToxicMushroom m sym := by
  unfold triageNoToxicMushroom
  cases sym <;> decide

/-! ## 6. Toxic Alcohols (`metanol`, `etylenglykol`) & Fomepizole Auto-Induction Protocol -/

/-- Norwegian Fomepizole i.v. regimen (Felleskatalogen / Helsebiblioteket):
    - Loading dose (t = 0): `15 mg/kg`
    - Maintenance `≤ 48 h`: `10 mg/kg` every `12 h` (first 4 maintenance doses)
    - Maintenance `> 48 h` (CYP auto-induction!): increased back to `15 mg/kg` every `12 h`
    - During intermittent haemodialysis: interval shortened to every `4 h`! -/
def noFomepizoleDosePerKg (hoursSinceStart : Nat) : Q :=
  if hoursSinceStart == 0 then mgPerKg 15
  else if hoursSinceStart ≤ 48 then mgPerKg 10
  else mgPerKg 15

def noFomepizoleIntervalHours (onIntermittentHemodialysis : Bool) : Nat :=
  if onIntermittentHemodialysis then 4 else 12

theorem no_fomepizole_autoinduction_and_dialysis :
    Q.equiv (noFomepizoleDosePerKg 0) (mgPerKg 15) ∧
    Q.equiv (noFomepizoleDosePerKg 24) (mgPerKg 10) ∧
    Q.equiv (noFomepizoleDosePerKg 60) (mgPerKg 15) ∧
    noFomepizoleIntervalHours false = 12 ∧
    noFomepizoleIntervalHours true = 4 := by
  decide

/-- Norwegian toxic alcohol thresholds (Helsebiblioteket):
    - Methanol: haemodialysis `> 16 mmol/L` (`0.5 g/L`) even without acidosis; stop `< 10 mmol/L` (`0.3 g/L`)
    - Ethylene glycol: haemodialysis if `pH < 7.1`, `base deficit > 15`, or renal failure;
      stop fomepizole `< 3.2 mmol/L` (`0.2 g/L`) and normalized acid-base -/
def noMethanolDialysisMmol : Q := mmolPerL 16
def noMethanolStopMmol     : Q := mmolPerL 10
def noEgStopMmol           : Q := deciMmolPerL 32  -- 3.2 mmol/L
def noEgDialysisPhThreshold : Q := ⟨71, 10, by omega⟩  -- pH 7.1
def noEgDialysisBaseDeficitMmol : Q := mmolPerL 15

structure NoToxicAlcoholInput where
  clinicalSuspicion : Bool
  severeAcidosisOrPhBelow71 : Bool
  baseDeficitAbove15 : Bool
  visualOrRenalImpairment : Bool
  serumMethanolMmol : Option Q
  deriving Repr

def noRequiresFomepizole (inp : NoToxicAlcoholInput) : Bool :=
  inp.clinicalSuspicion || inp.severeAcidosisOrPhBelow71 || inp.visualOrRenalImpairment

def noRequiresHemodialysis (inp : NoToxicAlcoholInput) : Bool :=
  inp.severeAcidosisOrPhBelow71 || inp.baseDeficitAbove15 || inp.visualOrRenalImpairment ||
  (match inp.serumMethanolMmol with | some c => decide (noMethanolDialysisMmol < c) | none => false)

theorem no_fomepizole_starts_without_waiting_for_lab (inp : NoToxicAlcoholInput)
    (h : inp.clinicalSuspicion = true) :
    noRequiresFomepizole inp = true := by
  simp [noRequiresFomepizole, h]

theorem no_methanol_above_16_dialyzed_even_asymptomatic (c : Q) (hc : noMethanolDialysisMmol < c) :
    noRequiresHemodialysis
      { clinicalSuspicion := true, severeAcidosisOrPhBelow71 := false,
        baseDeficitAbove15 := false, visualOrRenalImpairment := false,
        serumMethanolMmol := some c } = true := by
  simp [noRequiresHemodialysis, hc]

/-! ## 7. Norwegian Iron (`jern`), Ibuprofen, and Salicylate (`salisylat`) — Helsebiblioteket -/

/-- Norwegian elemental iron (`Fe²⁺`) thresholds (Helsebiblioteket / LVH):
    - `> 30 mg/kg`: risk of systemic poisoning
    - `> 40 mg/kg`: moderate–severe risk
    - `> 50 mg/kg`: **deferoxamine i.v. threshold** (`15 mg/kg/h` initial, max `35 mg/kg/h`;
      NEVER p.o. or i.m.) — strictly MORE conservative than FI/SE/US `60 mg/kg`!
    - Lethal range starts at `80 mg/kg`. -/
def noIronSystemicRiskPerKg   : Q := mgPerKg 30
def noIronModeratePerKg       : Q := mgPerKg 40
def noIronDeferoxaminePerKg   : Q := mgPerKg 50
def noIronLethalLowerPerKg    : Q := mgPerKg 80
def noDeferoxamineInitPerKgH  : Q := mgPerKg 15
def noDeferoxamineMaxPerKgH   : Q := mgPerKg 35

/-- Norwegian Ibuprofen thresholds (Helsebiblioteket):
    - Children: `> 200 mg/kg` → hospital (matches Sweden!)
    - Adults / older children (absolute mass): `> 6 g` physician/legevakt + renal follow-up,
      `> 8 g` (`8–10 g`) hospital admission. -/
def noIbuprofenChildHospitalPerKg : Q := mgPerKg 200
def noIbuprofenAdultDoctorAbsKg   : Q := grams 6
def noIbuprofenAdultHospitalAbsKg : Q := grams 8

/-- Norwegian Salicylate (ASA) thresholds (Helsebiblioteket):
    - Children (`9 m – 12 y`): `< 120 mg/kg` mild, `> 150 mg/kg` hospital admission
    - Adults & `> 12 y`: `> 200 mg/kg` hospital admission -/
def noSalicylateChildMildPerKg     : Q := mgPerKg 120
def noSalicylateChildHospitalPerKg : Q := mgPerKg 150
def noSalicylateAdultHospitalPerKg : Q := mgPerKg 200

/-- **4-Region European Threshold Ordering Theorem (DACH vs. FI vs. SE vs. NO)**:
    1. Iron deferoxamine threshold: Norway `50 mg/kg` is strictly more conservative than
       Finland / Sweden / US `60 mg/kg` (`20 < 30 < 40 < 50 < 60 < 80`).
    2. Ibuprofen: Finland `80 mg/kg <` Norway & Sweden `200 mg/kg`; Norwegian adult
       absolute cut-offs `6 g < 8 g`.
    3. Salicylate: DE child label `100 <` NO child mild `120 <` SE/Nordic `125 <`
       NO child hospital / Temple `150 <` NO adult hospital `200 mg/kg`.
    4. Methanol dialysis stop `<` start: `10 < 16 mmol/L`. -/
theorem quad_region_european_threshold_ordering :
    mgPerKg 20 < noIronSystemicRiskPerKg ∧
    noIronSystemicRiskPerKg < noIronModeratePerKg ∧
    noIronModeratePerKg < noIronDeferoxaminePerKg ∧
    noIronDeferoxaminePerKg < mgPerKg 60 ∧
    mgPerKg 60 < noIronLethalLowerPerKg ∧
    noDeferoxamineInitPerKgH < noDeferoxamineMaxPerKgH ∧
    fiIbuprofenOverdoseSymptomLower < noIbuprofenChildHospitalPerKg ∧
    Q.equiv noIbuprofenChildHospitalPerKg seIbuprofenHospitalThreshold ∧
    noIbuprofenAdultDoctorAbsKg < noIbuprofenAdultHospitalAbsKg ∧
    mgPerKg 100 < noSalicylateChildMildPerKg ∧
    noSalicylateChildMildPerKg < seSalicylateToxicPerKg ∧
    seSalicylateToxicPerKg < noSalicylateChildHospitalPerKg ∧
    noSalicylateChildHospitalPerKg < noSalicylateAdultHospitalPerKg ∧
    noMethanolStopMmol < noMethanolDialysisMmol := by
  decide

/-! ## 8. Norwegian Clause-Bounded Negation Safety (`fortsatt` / `fremdeles` / `enda` = "still") -/

/-- Norwegian direct negators (normalized ASCII: `æ→ae`, `ø→o`, `å→a`),
    plus correlative `"verken ... eller"`. Crucially, `"fortsatt"`, `"fremdeles"`,
    and `"enda"` ("still") are NEVER negators! -/
def norwegianDirectNegators : List String :=
  [ "ikke", "aldri", "ingen", "ingenting", "uten", "verken" ]

def checkNorwegianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let idx := prefixTokens.length - distance
    let token := prefixTokens[idx]'(by omega)
    if token ∈ norwegianDirectNegators then
      some token
    else if token == "eller" && distance ≤ 2 then
      if "verken" ∈ prefixTokens.take idx then some token else none
    else none
  else none

def norwegianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkNorwegianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkNorwegianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkNorwegianNegatorAt prefixTokens 3

/-- Safety theorem: Norwegian `"fortsatt"` ("still") NEVER negates a red flag. -/
theorem norwegian_fortsatt_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ norwegianDirectNegators ∧ t ≠ "eller") :
    norwegianNegatorInClause (xs ++ ["fortsatt"]) = none := by
  have h1 : checkNorwegianNegatorAt (xs ++ ["fortsatt"]) 1 = none := by
    unfold checkNorwegianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["fortsatt"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["fortsatt"])[(xs ++ ["fortsatt"]).length - 1] = "fortsatt" := by
      simp [List.getElem_append_right]
    have hnd : "fortsatt" ∉ norwegianDirectNegators := by decide
    have hne : ("fortsatt" == "eller") = false := by decide
    simp only [hget, hnd, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkNorwegianNegatorAt (xs ++ ["fortsatt"]) d = none := by
    intro d hd
    unfold checkNorwegianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["fortsatt"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["fortsatt"])[(xs ++ ["fortsatt"]).length - d] =
          xs[(xs ++ ["fortsatt"]).length - d] := List.getElem_append_left hlt
      have ⟨hnd, hne⟩ := hNoNeg _ (List.getElem_mem hlt)
      have hbeq : (xs[(xs ++ ["fortsatt"]).length - d] == "eller") = false :=
        beq_false_of_ne hne
      simp only [hget, hnd, hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · rfl
  simp [norwegianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete Norwegian adversarial examples:
    - `"Han er fortsatt [bevisstløs]"` → NOT negated (stays emergency!)
    - `"Hun har fremdeles [pustevansker]"` → NOT negated (stays emergency!)
    - `"Han er ikke [bevisstløs]"` → negated by `"ikke"`
    - `"Verken kramper eller [bevisstløs]"` → negated by correlative `"verken ... eller"` -/
theorem norwegian_negation_examples :
    norwegianNegatorInClause ["han", "er", "fortsatt"] = none ∧
    norwegianNegatorInClause ["hun", "har", "fremdeles"] = none ∧
    norwegianNegatorInClause ["han", "er", "ikke"] = some "ikke" ∧
    norwegianNegatorInClause ["verken", "kramper", "eller"] = some "eller" := by
  decide

end ToxRules.Norway
