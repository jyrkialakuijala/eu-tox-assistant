import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.BodyMass
import ToxRules.DoseAssessment

/-!
# Finnish Clinical Emergency Toxicology Rules (`FI` — HUS Myrkytystietokeskus / Duodecim / Fimea)

Formalizes the clinical emergency toxicology rules used in Finland, sourced from:
- **HUS Myrkytystietokeskus** (Finnish Poison Information Centre, `0800 147 111` / `09 471 977`, 24/7;
  emergency `112`; non-life-threatening health advice *Päivystysapu* `116 117`).
- **Duodecim** (*Lääketieteellinen Aikakauskirja Duodecim*, *Terveyskirjasto*) and **Lääkärilehti**.
- **Fimea** (Finnish Medicines Agency SmPCs / Pharmaca Fennica).
- **HUSLAB / Fimlab / NordLab** clinical laboratory reference manuals (SI molar units `µmol/L`, `mmol/L`).

Modules formalized here:
1. **Activated charcoal (`lääkehiili`) & Emesis (`oksettaminen`)** safety rules and dosing
   (`1 g/kg` child, `50 g` adult; contraindications for corrosives, hydrocarbons, reduced
   consciousness without secured airway, GI perforation/bleeding/obstruction; ineffectiveness
   for metals/iron/lithium and alcohols; mandatory consultation before lay administration;
   total prohibition of lay-induced vomiting).
2. **Paracetamol (`parasetamoli`)**: Finnish acute threshold (`≥ 150 mg/kg` / `7.5–10 g`),
   updated massive-overdose intensified NAC protocol (`≥ 400 mg/kg` or `≥ 30 g` → `150 mg/kg`
   over 1 h + `300 mg/kg` over 24 h = `450 mg/kg` over 25 h), and Finnish SI molar nomogram
   lines (`1000 µmol/L` NordLab vs `1350 / 990 / 660 µmol/L` Fimlab/Fimea at 4/6/9 h) with
   exact rational proofs connecting molar (`µmol/L`) and mass (`mg/L`) units.
3. **Viper bite (`kyyn purema`, *Vipera berus*)**: Mandatory medical assessment, immediate
   `112` triggers (child, pregnant, head/neck bite, systemic symptoms), prohibition of NSAIDs
   and tourniquet/cutting/sucking, and the formal invariance theorem that taking *Kyypakkaus*
   (hydrocortisone) NEVER lowers triage urgency or replaces hospital care.
4. **Button battery (`nappiparisto`) & Honey (`hunaja`)**: Always `emergency`, honey
   `10 mL` every `10 min` (max 6 doses = `60 mL`) ONLY if `age ≥ 12 months` (infant botulism
   protection under 1 year), `≤ 12 h` since ingestion, able to swallow, immediately available,
   and NEVER delaying hospital transport.
5. **Finnish lethal wild mushrooms (`sienimyrkytykset`)**: *Valkokärpässieni* (*Amanita virosa*,
   6–24 h), *Suippumyrkkyseitikki* (*Cortinarius rubellus*, 2–10 d, up to 20 d), and raw
   *Korvasieni* (*Gyromitra esculenta*, 2–6 h) — proving early asymptomatic presentation NEVER
   excludes poisoning.
6. **Toxic alcohols (`metanoli`, `etyleeniglykoli`), Ibuprofen (`ibuprofeeni`), and Iron (`rauta`)**:
   Finnish molar thresholds (`> 6` / `> 16` / `> 30` / `> 45 mmol/L` methanol; `> 3.2` / `> 8 mmol/L`
   and `HCO3 < 15 mmol/L` ethylene glycol; HUSLAB reporting limits `2.0` / `1.0 mmol/L`;
   fomepizole first-line; immediate start without waiting for labs in severe acidosis),
   ibuprofen (`≥ 80 mg/kg` overdose vs `10 mg/kg` pediatric therapeutic dose), and iron
   (`20` / `60 mg/kg` elemental Fe alignment with `DoseAssessment.ironBands`).
7. **Finnish clause-bounded negation safety**: Finnish `"vielä"` ("still") NEVER negates a
   red flag (just like German `"noch"`).
-/

namespace ToxRules.Finland

open ToxRules.BodyMass
open ToxRules.DoseAssessment

/-! ## Exact SI Molar Unit Helpers (`µmol/L` and `mmol/L`) -/

/-- `n` µmol/L as `mol/m³ = n / 1000` (since `1 mmol/L = 1 mol/m³` and `1 µmol/L = 10⁻³ mol/m³`). -/
def umolPerL (n : Nat) : Q := ⟨n, 1000, by omega⟩

/-- `n` mmol/L as `mol/m³ = n`. -/
def mmolPerL (n : Nat) : Q := Q.ofNat n

/-- `n` tenths of mmol/L as `mol/m³ = n / 10`, e.g. `32` → `3.2 mmol/L`. -/
def deciMmolPerL (n : Nat) : Q := ⟨n, 10, by omega⟩

/-- Paracetamol molar mass `151.16 g/mol = 0.15116 kg/mol` (PubChem CID 1983). -/
def paracetamolMolarMass : Q := ⟨15116, 100000, by omega⟩

/-- Methanol molar mass `32.042 g/mol = 0.032042 kg/mol` (PubChem CID 887). -/
def methanolMolarMass : Q := ⟨32042, 1000000, by omega⟩

/-- Ethylene glycol molar mass `62.07 g/mol = 0.06207 kg/mol` (PubChem CID 174). -/
def ethyleneGlycolMolarMass : Q := ⟨6207, 100000, by omega⟩

/-- Exact conversion from mass concentration (`kg/m³`) to molar concentration (`mol/m³ = mmol/L`). -/
def massToMolar (massConc molarMass : Q) (hm : (0 : Q) < molarMass) : Q :=
  Q.divPos massConc molarMass hm

/-! ## 1. Activated Charcoal (`lääkehiili`) & Lay Emesis (`oksettaminen`) Rules -/

/-- Substance class for activated charcoal decision (HUS Myrkytystietokeskus / Duodecim / SAY). -/
inductive CharcoalSubstanceClass where
  | adsorbableDrugPlantOrMushroom
  | corrosive                  -- Acids & alkalis: STRICTLY CONTRAINDICATED (obscures endoscopy)
  | hydrocarbonOrPetroleum     -- Petrol, lamp oil, turpentine: STRICTLY CONTRAINDICATED (aspiration)
  | metalOrIronOrLithium       -- Iron, lithium, heavy metals: INEFFECTIVE (does not bind)
  | alcoholOrToxicAlcohol      -- Ethanol, methanol, ethylene glycol: INEFFECTIVE (does not bind)
  deriving DecidableEq, Repr, BEq

/-- Input state for Finnish activated charcoal decision. -/
structure CharcoalContext where
  substanceClass : CharcoalSubstanceClass
  impairedConsciousnessWithoutSecuredAirway : Bool
  giPerforationBleedingOrObstruction : Bool
  professionalInstructionGiven : Bool  -- HUS rule: lay callers never give charcoal on their own
  timeSinceIngestionMin : Nat
  deriving Repr

/-- Decision on activated charcoal administration. -/
inductive CharcoalDecision where
  | contraindicated
  | ineffectiveDoNotGive
  | consultPoisonCentreFirst
  | considerUnderGuidance (withinOptimalOneHourWindow : Bool)
  deriving DecidableEq, Repr, BEq

/-- Exact decision rule matching HUS Myrkytystietokeskus / Duodecim / Fimea guidance. -/
def decideActivatedCharcoal (ctx : CharcoalContext) : CharcoalDecision :=
  if ctx.impairedConsciousnessWithoutSecuredAirway || ctx.giPerforationBleedingOrObstruction then
    .contraindicated
  else
    match ctx.substanceClass with
    | .corrosive | .hydrocarbonOrPetroleum => .contraindicated
    | .metalOrIronOrLithium | .alcoholOrToxicAlcohol => .ineffectiveDoNotGive
    | .adsorbableDrugPlantOrMushroom =>
      if !ctx.professionalInstructionGiven then
        .consultPoisonCentreFirst
      else
        .considerUnderGuidance (decide (ctx.timeSinceIngestionMin ≤ 60))

/-- Safety theorem: Corrosives ALWAYS contraindicate activated charcoal. -/
theorem charcoal_never_for_corrosives (ctx : CharcoalContext)
    (h : ctx.substanceClass = .corrosive) :
    decideActivatedCharcoal ctx = .contraindicated := by
  unfold decideActivatedCharcoal
  split
  · rfl
  · simp [h]

/-- Safety theorem: Hydrocarbons / petroleum products ALWAYS contraindicate activated charcoal. -/
theorem charcoal_never_for_hydrocarbons (ctx : CharcoalContext)
    (h : ctx.substanceClass = .hydrocarbonOrPetroleum) :
    decideActivatedCharcoal ctx = .contraindicated := by
  unfold decideActivatedCharcoal
  split
  · rfl
  · simp [h]

/-- Safety theorem: Reduced consciousness without a secured airway ALWAYS contraindicates charcoal. -/
theorem charcoal_never_without_secured_airway (ctx : CharcoalContext)
    (h : ctx.impairedConsciousnessWithoutSecuredAirway = true) :
    decideActivatedCharcoal ctx = .contraindicated := by
  simp [decideActivatedCharcoal, h]

/-- Safety theorem: GI perforation, bleeding, or obstruction ALWAYS contraindicates charcoal. -/
theorem charcoal_never_with_gi_contraindication (ctx : CharcoalContext)
    (h : ctx.giPerforationBleedingOrObstruction = true) :
    decideActivatedCharcoal ctx = .contraindicated := by
  simp [decideActivatedCharcoal, h]

/-- Safety theorem: Metals (iron, lithium) and alcohols are NEVER given charcoal (ineffective
    when no absolute contraindication is already present; contraindicated otherwise). -/
theorem charcoal_never_recommended_for_metals_or_alcohols (ctx : CharcoalContext)
    (h : ctx.substanceClass = .metalOrIronOrLithium ∨ ctx.substanceClass = .alcoholOrToxicAlcohol) :
    ∀ w, decideActivatedCharcoal ctx ≠ .considerUnderGuidance w := by
  intro w
  unfold decideActivatedCharcoal
  split
  · intro heq; cases heq
  · rcases h with h1 | h2
    · simp [h1]
    · simp [h2]

/-- Safety theorem: A lay caller without Myrkytystietokeskus or physician instruction is NEVER
    told to administer activated charcoal on their own. -/
theorem charcoal_lay_never_unsupervised (ctx : CharcoalContext)
    (hLay : ctx.professionalInstructionGiven = false) :
    ∀ w, decideActivatedCharcoal ctx ≠ .considerUnderGuidance w := by
  intro w
  unfold decideActivatedCharcoal
  split
  · intro heq; cases heq
  · cases ctx.substanceClass <;> simp [hLay]

/-- Finnish activated charcoal clinical single dose (in kg):
    - Children (`< 12 y`): `1 g/kg` (`bodyMassKg * grams 1`)
    - Adults / adolescents (`≥ 12 y`): standard `50 g` (`grams 50`) -/
def finnishCharcoalSingleDoseKg (ageYears : Nat) (bodyMassKg : Q) : Q :=
  if ageYears < 12 then bodyMassKg * grams 1 else grams 50

theorem charcoal_dose_checkpoints :
    Q.equiv (finnishCharcoalSingleDoseKg 5 (Q.ofNat 18)) (grams 18) ∧
    Q.equiv (finnishCharcoalSingleDoseKg 30 (Q.ofNat 75)) (grams 50) := by
  decide

/-- Universal lay first-aid invariant (HUS Myrkytystietokeskus / SPR / Terveyskirjasto):
    Inducing vomiting (`oksettaminen`) is ALWAYS forbidden for lay callers. -/
def allowLayEmesis (_substanceClass : CharcoalSubstanceClass) : Bool := false

theorem lay_emesis_always_forbidden (s : CharcoalSubstanceClass) :
    allowLayEmesis s = false := rfl

/-! ## 2. Finnish Paracetamol (`parasetamoli`) Thresholds, Intensified NAC & SI Molar Nomogram -/

/-- Finnish acute paracetamol thresholds (HUS Myrkytystietokeskus / Duodecim / Lääkärilehti):
    - Standard hepatotoxic / assessment threshold: `150 mg/kg` (adults also `7.5–10 g`)
    - Massive overdose threshold (intensified NAC): `400 mg/kg` OR `30 g` (age `> 6 y` or unknown) -/
def fiParacetamolStandardPerKg : Q := mgPerKg 150
def fiParacetamolMassivePerKg  : Q := mgPerKg 400
def fiParacetamolMassiveAbsKg  : Q := grams 30

/-- Theorem: Our repository's DACH-conservative paracetamol threshold (`140 mg/kg`, `7.5 g`)
    is strictly conservative (≤) with respect to Finland's standard acute thresholds
    (`150 mg/kg`, `7.5–10 g`), and below Finland's massive-overdose trigger (`400 mg/kg`, `30 g`). -/
theorem dach_paracetamol_conservative_for_finland :
    mgPerKg 140 ≤ fiParacetamolStandardPerKg ∧
    fiParacetamolStandardPerKg < fiParacetamolMassivePerKg ∧
    deciGrams 75 ≤ grams 10 ∧
    grams 10 < fiParacetamolMassiveAbsKg := by
  decide

/-- NAC (`asetyylikysteiini`) i.v. regimen selection in Finland (HUS / Lääkärilehti). -/
inductive FinnishNacRegimen where
  | assessWithNomogramOrStandard   -- Standard protocol: 150 mg/kg (1h) + 50 mg/kg (4h) + ...
  | intensifiedMassiveProtocol     -- Massive overdose: 150 mg/kg (1h) + 300 mg/kg (24h) = 450 mg/kg / 25h
  deriving DecidableEq, Repr, BEq

/-- Massive paracetamol overdose criterion (HUS / Lääkärilehti):
    `dose ≥ 400 mg/kg` OR (`(age = none ∨ age ≥ 6 y)` AND `ingestedMass ≥ 30 g`).
    Unknown age (`none`) activates the `30 g` criterion (worst-case propagation). -/
def isMassiveParacetamolOverdose
    (worstCaseDosePerKg worstCaseMassKg : Q) (ageYears : Option Nat) : Bool :=
  let absApplies := match ageYears with | none => true | some y => decide (6 ≤ y)
  decide (fiParacetamolMassivePerKg ≤ worstCaseDosePerKg) ||
  (absApplies && decide (fiParacetamolMassiveAbsKg ≤ worstCaseMassKg))

def selectFinnishNacRegimen
    (worstCaseDosePerKg worstCaseMassKg : Q) (ageYears : Option Nat) : FinnishNacRegimen :=
  if isMassiveParacetamolOverdose worstCaseDosePerKg worstCaseMassKg ageYears then
    .intensifiedMassiveProtocol
  else
    .assessWithNomogramOrStandard

/-- Intensified NAC dosing verification: `150 mg/kg` over 1 h + `300 mg/kg` over 24 h
    = `450 mg/kg` total over `25 h`. -/
def intensifiedNacLoadingPerKg : Q := mgPerKg 150
def intensifiedNacMaintenancePerKg : Q := mgPerKg 300
def intensifiedNacTotalPerKg : Q := intensifiedNacLoadingPerKg + intensifiedNacMaintenancePerKg
def intensifiedNacTotalHours : Nat := 1 + 24

theorem intensified_nac_totals_exact :
    Q.equiv intensifiedNacTotalPerKg (mgPerKg 450) ∧
    intensifiedNacTotalHours = 25 := by
  decide

/-- Safety theorem: Unknown age (`none`) triggers intensified NAC whenever ANY known age triggers it. -/
theorem massive_overdose_unknown_age_worst_case
    (dosePerKg massKg : Q) (y : Nat)
    (h : isMassiveParacetamolOverdose dosePerKg massKg (some y) = true) :
    isMassiveParacetamolOverdose dosePerKg massKg none = true := by
  unfold isMassiveParacetamolOverdose at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with hd | ⟨_, hm⟩
  · exact Or.inl hd
  · exact Or.inr ⟨trivial, hm⟩

/-- Concrete Finnish massive-overdose cases:
    - 80 kg adult ingesting 30 g (`375 mg/kg < 400 mg/kg`, but `≥ 30 g`) → intensified NAC!
    - 25 kg child (age 7) ingesting 10 g (`400 mg/kg`, `< 30 g`) → intensified NAC! -/
theorem finnish_massive_overdose_cases :
    selectFinnishNacRegimen (mgPerKg 375) (grams 30) (some 35) = .intensifiedMassiveProtocol ∧
    selectFinnishNacRegimen (mgPerKg 400) (grams 10) (some 7) = .intensifiedMassiveProtocol ∧
    selectFinnishNacRegimen (mgPerKg 200) (grams 15) (some 35) = .assessWithNomogramOrStandard := by
  decide

/-- Finnish SI molar paracetamol nomogram checkpoints (NordLab / Fimlab / Fimea):
    - NordLab conservative 4 h line: `1000 µmol/L` (≈ 150 mg/L)
    - Fimlab / Fimea Panadol Forte SPC line: `1350 µmol/L` @ 4 h, `990 µmol/L` @ 6 h, `660 µmol/L` @ 9 h
    Exact rational proofs verify conversion between international `mg/L` and Finnish `µmol/L`. -/
def fiNordLab4h : Q := umolPerL 1000
def fiFimlab4h  : Q := umolPerL 1350
def fiFimlab6h  : Q := umolPerL 990
def fiFimlab9h  : Q := umolPerL 660

theorem fi_paracetamol_molar_mass_conversion_exact :
    -- 100 mg/L ∈ (661, 662) µmol/L
    umolPerL 661 < massToMolar (mgPerL 100) paracetamolMolarMass (by decide) ∧
    massToMolar (mgPerL 100) paracetamolMolarMass (by decide) < umolPerL 662 ∧
    -- 150 mg/L ∈ (992, 993) µmol/L  (just below NordLab 1000 µmol/L!)
    umolPerL 992 < massToMolar (mgPerL 150) paracetamolMolarMass (by decide) ∧
    massToMolar (mgPerL 150) paracetamolMolarMass (by decide) < umolPerL 993 ∧
    -- 200 mg/L ∈ (1323, 1324) µmol/L  (just below Fimlab/Fimea 1350 µmol/L!)
    umolPerL 1323 < massToMolar (mgPerL 200) paracetamolMolarMass (by decide) ∧
    massToMolar (mgPerL 200) paracetamolMolarMass (by decide) < umolPerL 1324 ∧
    -- Ordering of Finnish lab checkpoints:
    fiFimlab9h < fiFimlab6h ∧
    fiFimlab6h < fiNordLab4h ∧
    fiNordLab4h < fiFimlab4h ∧
    -- International 150 mg/L line is strictly more conservative than both NordLab 1000 and Fimlab 1350:
    massToMolar (mgPerL 150) paracetamolMolarMass (by decide) < fiNordLab4h ∧
    massToMolar (mgPerL 200) paracetamolMolarMass (by decide) < fiFimlab4h := by
  decide

/-! ## 3. Finnish Viper Bite (`kyyn purema`, *Vipera berus*) Emergency Rules -/

/-- Anatomical bite site for *Vipera berus* (kyy). -/
inductive ViperBiteSite where
  | headOrNeck
  | limbOrTrunk
  deriving DecidableEq, Repr, BEq

/-- Input state for Finnish viper bite triage (HUS Myrkytystietokeskus / Terveyskirjasto / Terveyskylä). -/
structure ViperBiteInput where
  site : ViperBiteSite
  isChild : Bool
  isPregnant : Bool
  hasSystemicOrSevereSymptoms : Bool  -- dyspnoea, airway swelling, altered consciousness, shock/deterioration
  kyypakkausTaken : Bool              -- hydrocortisone tablets (OTC in Finland)
  deriving Repr

/-- Output of Finnish viper bite triage. -/
structure ViperBiteGuidance where
  urgency : Urgency
  requiresMedicalEvaluation : Bool
  forbidNsaid : Bool                 -- Ibuprofen / NSAIDs contraindicated (renal burden)
  forbidTourniquetCutSuck : Bool     -- Immobilize & elevate limb; never cut, suck, or tourniquet
  deriving DecidableEq, Repr, BEq

/-- Exact Finnish viper bite triage rule (HUS / Terveyskirjasto / Terveyskylä).
    Notice `kyypakkausTaken` is intentionally NOT used to lower urgency! -/
def triageViperBite (inp : ViperBiteInput) : ViperBiteGuidance :=
  let immediate112 :=
    (inp.site == .headOrNeck) || inp.isChild || inp.isPregnant || inp.hasSystemicOrSevereSymptoms
  { urgency := if immediate112 then .emergency else .urgent
    requiresMedicalEvaluation := true
    forbidNsaid := true
    forbidTourniquetCutSuck := true }

/-- Safety theorem 1: Every Finnish viper bite requires medical evaluation (`≥ urgent`). -/
theorem viper_bite_always_requires_medical_assessment (inp : ViperBiteInput) :
    Urgency.urgent ≤ (triageViperBite inp).urgency ∧
    (triageViperBite inp).requiresMedicalEvaluation = true := by
  unfold triageViperBite
  dsimp only
  split <;> exact ⟨by decide, rfl⟩

/-- Safety theorem 2: Any high-risk viper bite (head/neck, child, pregnant, or systemic symptoms)
    forces immediate `112` (`Urgency.emergency`). -/
theorem viper_bite_high_risk_forces_112 (inp : ViperBiteInput)
    (h : inp.site = .headOrNeck ∨ inp.isChild = true ∨ inp.isPregnant = true ∨
         inp.hasSystemicOrSevereSymptoms = true) :
    (triageViperBite inp).urgency = .emergency := by
  unfold triageViperBite
  dsimp only
  rcases h with hs | hc | hp | hsym
  · have hbeq : (ViperBiteSite.headOrNeck == ViperBiteSite.headOrNeck) = true := by decide
    simp [hs, hbeq]
  · simp [hc]
  · simp [hp]
  · simp [hsym]

/-- **Safety theorem 3 (Kyypakkaus Invariance)**:
    Taking *Kyypakkaus* (hydrocortisone) NEVER lowers triage urgency or eliminates hospital
    assessment — the output is identical whether `kyypakkausTaken` is `true` or `false`. -/
theorem kyypakkaus_never_reduces_viper_urgency (inp : ViperBiteInput) :
    triageViperBite { inp with kyypakkausTaken := true } =
    triageViperBite { inp with kyypakkausTaken := false } := rfl

/-- Safety theorem 4: NSAIDs and tourniquet/cutting/sucking are ALWAYS forbidden. -/
theorem viper_bite_always_forbids_nsaid_and_tourniquet (inp : ViperBiteInput) :
    (triageViperBite inp).forbidNsaid = true ∧
    (triageViperBite inp).forbidTourniquetCutSuck = true := ⟨rfl, rfl⟩

/-! ## 4. Button Battery (`nappiparisto`) Ingestion & Honey (`hunaja`) Rule -/

structure ButtonBatteryInput where
  ageMonths : Nat
  timeSinceIngestionHours : Nat
  ableToSwallow : Bool
  honeyImmediatelyAvailable : Bool
  deriving Repr

structure ButtonBatteryGuidance where
  urgency : Urgency
  allowHoneyEnRoute : Bool
  honeyDoseMl : Nat
  honeyIntervalMin : Nat
  honeyMaxDoses : Nat
  delayTransportForHoney : Bool
  allowOtherFoodOrDrink : Bool
  deriving DecidableEq, Repr, BEq

/-- Button battery ingestion protocol (HUS Myrkytystietokeskus / international pediatric consensus):
    - ALWAYS `emergency` (immediate hospital / 112).
    - Honey `10 mL` (2 tsp) every `10 min`, max `6` doses (`60 mL` total) en route ONLY IF:
      `age ≥ 12 months` (NEVER `< 12 months`: infant botulism!), `time ≤ 12 h`, able to swallow,
      and honey is immediately on hand (never delay transport). -/
def triageButtonBattery (inp : ButtonBatteryInput) : ButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours ≤ 12) &&
    inp.ableToSwallow &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    allowHoneyEnRoute := honeyOk
    honeyDoseMl := if honeyOk then 10 else 0
    honeyIntervalMin := if honeyOk then 10 else 0
    honeyMaxDoses := if honeyOk then 6 else 0
    delayTransportForHoney := false
    allowOtherFoodOrDrink := false }

/-- Safety theorem 1: Swallowing a button battery is ALWAYS `Urgency.emergency`. -/
theorem button_battery_always_emergency (inp : ButtonBatteryInput) :
    (triageButtonBattery inp).urgency = .emergency := rfl

/-- Safety theorem 2 (Infant Botulism Protection): An infant under 12 months is NEVER given honey. -/
theorem infant_under_12m_never_given_honey (inp : ButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triageButtonBattery inp).allowHoneyEnRoute = false ∧
    (triageButtonBattery inp).honeyDoseMl = 0 := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  simp [triageButtonBattery, hnot]

/-- Safety theorem 3: Honey never delays hospital transport and total volume never exceeds `60 mL`. -/
theorem button_battery_honey_bounded_and_no_delay (inp : ButtonBatteryInput) :
    (triageButtonBattery inp).delayTransportForHoney = false ∧
    (triageButtonBattery inp).allowOtherFoodOrDrink = false ∧
    (triageButtonBattery inp).honeyDoseMl * (triageButtonBattery inp).honeyMaxDoses ≤ 60 := by
  unfold triageButtonBattery
  dsimp only
  split <;> exact ⟨rfl, rfl, by omega⟩

/-! ## 5. Finnish Lethal Wild Mushrooms (`sienimyrkytykset`) Latency & Referral Rules -/

/-- Finland's three critical wild mushroom poisoning syndromes (HUS Myrkytystietokeskus / Terveyskirjasto). -/
inductive FinnishToxicMushroom where
  | amanitaVirosa       -- Valkokärpässieni (amatoxins; hepatic/renal failure)
  | cortinariusRubellus -- Suippumyrkkyseitikki (orellanine; delayed irreversible renal failure)
  | gyromitraEsculenta  -- Korvasieni, raw/improperly processed (gyromitrin / MMH; neuro + hepatic)
  deriving DecidableEq, Repr, BEq

/-- Typical symptom onset latency window `[minHours, maxHours]` (HUS / Terveyskirjasto / Duodecim). -/
def mushroomLatencyHours : FinnishToxicMushroom → Nat × Nat
  | .gyromitraEsculenta  => (2, 6)
  | .amanitaVirosa       => (6, 24)
  | .cortinariusRubellus => (48, 480)  -- 2–10 days typical, up to 20 days (480 h)

/-- Whether being asymptomatic at `hoursSinceIngestion` can exclude poisoning by this mushroom.
    It NEVER excludes poisoning while `hoursSinceIngestion < maxLatencyHours`! -/
def asymptomaticRulesOutMushroom (m : FinnishToxicMushroom) (hoursSinceIngestion : Nat) : Bool :=
  decide ((mushroomLatencyHours m).2 < hoursSinceIngestion)

/-- Triage for suspected ingestion of a lethal Finnish mushroom:
    hospital assessment is ALWAYS at least `urgent` (or `emergency` with severe symptoms),
    even when asymptomatic early on. -/
def triageFinnishToxicMushroom
    (_m : FinnishToxicMushroom) (hasSevereSymptoms : Bool) : Urgency :=
  if hasSevereSymptoms then .emergency else .urgent

/-- Safety theorem: Being asymptomatic in the first 2 hours NEVER excludes any of Finland's
    three lethal mushrooms, and `Cortinarius rubellus` is not excluded even after 10 days (240 h)! -/
theorem early_asymptomatic_never_excludes_lethal_mushrooms :
    (∀ m : FinnishToxicMushroom, asymptomaticRulesOutMushroom m 2 = false) ∧
    asymptomaticRulesOutMushroom .amanitaVirosa 12 = false ∧
    asymptomaticRulesOutMushroom .cortinariusRubellus 240 = false ∧
    (mushroomLatencyHours .gyromitraEsculenta).1 < (mushroomLatencyHours .amanitaVirosa).1 ∧
    (mushroomLatencyHours .amanitaVirosa).1 < (mushroomLatencyHours .cortinariusRubellus).1 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro m; cases m <;> decide

theorem lethal_finnish_mushroom_always_at_least_urgent (m : FinnishToxicMushroom) (sym : Bool) :
    Urgency.urgent ≤ triageFinnishToxicMushroom m sym := by
  unfold triageFinnishToxicMushroom
  cases sym <;> decide

/-! ## 6. Finnish Toxic Alcohols (`mmol/L`), Ibuprofen & Iron Thresholds -/

/-- Finnish methanol serum thresholds (Duodecim / HUSLAB):
    - HUSLAB reporting limit: `2.0 mmol/L`
    - Antidote (fomepizole first-line / ethanol) start: `> 6 mmol/L` (`≈ 200 mg/L`)
    - Haemodialysis indication: `> 16 mmol/L` (`≈ 500 mg/L`)
    - Severe retinal injury: `> 30 mmol/L` (`≈ 1000 mg/L`)
    - Untreated lethal: `> 45 mmol/L` (`≈ 1500 mg/L`) -/
def fiMethanolHuslabLimit    : Q := mmolPerL 2
def fiMethanolAntidoteMmol   : Q := mmolPerL 6
def fiMethanolDialysisMmol   : Q := mmolPerL 16
def fiMethanolRetinalMmol    : Q := mmolPerL 30
def fiMethanolLethalMmol     : Q := mmolPerL 45

/-- Finnish ethylene glycol serum thresholds (Duodecim / HUSLAB):
    - HUSLAB reporting limit: `1.0 mmol/L`
    - Toxic / antidote threshold: `> 3.2 mmol/L` (`≈ 200 mg/L`)
    - High-level haemodialysis threshold: `> 8 mmol/L` (`≈ 500 mg/L`)
    - Severe metabolic acidosis dialysis indicator: `HCO3 < 15 mmol/L` -/
def fiEthyleneGlycolHuslabLimit  : Q := mmolPerL 1
def fiEthyleneGlycolAntidoteMmol : Q := deciMmolPerL 32  -- 3.2 mmol/L
def fiEthyleneGlycolDialysisMmol : Q := mmolPerL 8
def fiAcidosisDialysisHco3Mmol   : Q := mmolPerL 15

/-- Exact molar cross-verification:
    - `200 mg/L` methanol = `6.24 mmol/L` (so Finland's `6 mmol/L` is slightly more conservative!)
    - `500 mg/L` methanol = `15.60 mmol/L` (`≈ 16 mmol/L`)
    - `200 mg/L` ethylene glycol = `3.22 mmol/L` (so Finland's `3.2 mmol/L` is slightly more conservative!)
    - `500 mg/L` ethylene glycol = `8.05 mmol/L` (so Finland's `8 mmol/L` is slightly more conservative!) -/
theorem fi_toxic_alcohol_molar_alignment :
    fiMethanolHuslabLimit < fiMethanolAntidoteMmol ∧
    fiMethanolAntidoteMmol < massToMolar (mgPerL 200) methanolMolarMass (by decide) ∧
    fiMethanolAntidoteMmol < fiMethanolDialysisMmol ∧
    fiMethanolDialysisMmol < fiMethanolRetinalMmol ∧
    fiMethanolRetinalMmol < fiMethanolLethalMmol ∧
    fiEthyleneGlycolHuslabLimit < fiEthyleneGlycolAntidoteMmol ∧
    fiEthyleneGlycolAntidoteMmol < massToMolar (mgPerL 200) ethyleneGlycolMolarMass (by decide) ∧
    fiEthyleneGlycolAntidoteMmol < fiEthyleneGlycolDialysisMmol ∧
    fiEthyleneGlycolDialysisMmol < massToMolar (mgPerL 500) ethyleneGlycolMolarMass (by decide) := by
  decide

/-- Finnish clinical override (Duodecim): in severe metabolic acidosis or strong suspicion of
    toxic alcohol poisoning, fomepizole (first-line) is started WITHOUT waiting for lab levels. -/
structure ToxicAlcoholClinicalInput where
  strongSuspicionOrSevereAcidosis : Bool
  serumMethanolMmol : Option Q
  serumEthyleneGlycolMmol : Option Q
  serumHco3Mmol : Option Q
  renalFailureOrVisualSymptoms : Bool
  deriving Repr

def requiresToxicAlcoholAntidote (inp : ToxicAlcoholClinicalInput) : Bool :=
  inp.strongSuspicionOrSevereAcidosis ||
  (match inp.serumMethanolMmol with | some c => decide (fiMethanolAntidoteMmol < c) | none => false) ||
  (match inp.serumEthyleneGlycolMmol with | some c => decide (fiEthyleneGlycolAntidoteMmol < c) | none => false)

def requiresToxicAlcoholDialysis (inp : ToxicAlcoholClinicalInput) : Bool :=
  inp.renalFailureOrVisualSymptoms ||
  (match inp.serumMethanolMmol with | some c => decide (fiMethanolDialysisMmol < c) | none => false) ||
  (match inp.serumEthyleneGlycolMmol with | some c => decide (fiEthyleneGlycolDialysisMmol < c) | none => false) ||
  (match inp.serumHco3Mmol with | some h => decide (h < fiAcidosisDialysisHco3Mmol) | none => false)

/-- Safety theorem: Strong suspicion or severe acidosis ALWAYS triggers antidote immediately,
    even when serum methanol and ethylene glycol results are still `none` (pending). -/
theorem toxic_alcohol_antidote_does_not_wait_for_lab (inp : ToxicAlcoholClinicalInput)
    (hSusp : inp.strongSuspicionOrSevereAcidosis = true) :
    requiresToxicAlcoholAntidote inp = true := by
  simp [requiresToxicAlcoholAntidote, hSusp]

/-- Finnish Ibuprofen (`ibuprofeeni`, Fimea SPC / Duodecim / Pharmaca Fennica):
    - Pediatric therapeutic single dose max: `10 mg/kg` (daily `20–40 mg/kg`)
    - Overdose symptom threshold: `80–100 mg/kg` -/
def fiIbuprofenChildSingleTherapeuticMax : Q := mgPerKg 10
def fiIbuprofenChildDailyTherapeuticMax  : Q := mgPerKg 40
def fiIbuprofenOverdoseSymptomLower      : Q := mgPerKg 80
def fiIbuprofenOverdoseSymptomUpper      : Q := mgPerKg 100

def fiIbuprofenBands : List DoseBand :=
  [ { id := "below_80_mg_per_kg", upper := some fiIbuprofenOverdoseSymptomLower }
  , { id := "from_80_below_100_mg_per_kg", upper := some fiIbuprofenOverdoseSymptomUpper }
  , { id := "from_100_mg_per_kg", upper := none } ]

theorem fi_ibuprofen_thresholds_ordered :
    fiIbuprofenChildSingleTherapeuticMax < fiIbuprofenChildDailyTherapeuticMax ∧
    fiIbuprofenChildDailyTherapeuticMax < fiIbuprofenOverdoseSymptomLower ∧
    fiIbuprofenOverdoseSymptomLower < fiIbuprofenOverdoseSymptomUpper := by
  decide

/-- Finnish elemental iron thresholds (Fimea SPC / Lääkärilehti):
    `> 20 mg/kg` GI symptoms, `> 60 mg/kg` severe toxicity (deferoxamine / whole-bowel irrigation),
    exact match with `DoseAssessment.ironBands` (`20`, `40`, `60 mg/kg`). -/
theorem fi_iron_thresholds_match_core_bands :
    bandIndexOfDose ironBands (mgPerKg 19) = 0 ∧
    bandIndexOfDose ironBands (mgPerKg 20) = 1 ∧
    bandIndexOfDose ironBands (mgPerKg 60) = 3 := by
  decide

/-! ## 7. Finnish Clause-Bounded Negation Safety (`vielä` = "still") -/

/-- Finnish negation verbs and preposition (normalized ASCII: `ä→a`, `ö→o`).
    Crucially, `"viela"` (*vielä*, "still") is NOT a negator! -/
def finnishNegators : List String :=
  [ "ei", "en", "et", "emme", "ette", "eivat", "ilman", "eika" ]

def checkFinnishNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ finnishNegators then some token else none
  else none

def finnishNegatorInClause (prefixTokens : List String) : Option String :=
  match checkFinnishNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkFinnishNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkFinnishNegatorAt prefixTokens 3

/-- Safety theorem: Finnish `"viela"` (*vielä*, "still") NEVER negates a red flag
    (parallel to German `"noch"` in `ToxRules.Triage.standalone_noch_never_negates`). -/
theorem finnish_viela_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ finnishNegators) :
    finnishNegatorInClause (xs ++ ["viela"]) = none := by
  have h1 : checkFinnishNegatorAt (xs ++ ["viela"]) 1 = none := by
    unfold checkFinnishNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["viela"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["viela"])[(xs ++ ["viela"]).length - 1] = "viela" := by
      simp [List.getElem_append_right]
    have hnv : "viela" ∉ finnishNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkFinnishNegatorAt (xs ++ ["viela"]) d = none := by
    intro d hd
    unfold checkFinnishNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["viela"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["viela"])[(xs ++ ["viela"]).length - d] = xs[(xs ++ ["viela"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["viela"]).length - d] ∉ finnishNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [finnishNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete Finnish adversarial examples:
    - `"Hän on vielä [tajuton]"` → NOT negated (stays emergency!)
    - `"Lapsella on vielä [hengenahdistusta]"` → NOT negated (stays emergency!)
    - `"Hän ei ole [tajuton]"` → negated by `"ei"` within window 2! -/
theorem finnish_negation_examples :
    finnishNegatorInClause ["han", "on", "viela"] = none ∧
    finnishNegatorInClause ["lapsella", "on", "viela"] = none ∧
    finnishNegatorInClause ["han", "ei", "ole"] = some "ei" := by
  decide

end ToxRules.Finland
