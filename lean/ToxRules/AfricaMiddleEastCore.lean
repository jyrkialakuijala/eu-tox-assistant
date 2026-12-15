import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.DoseAssessment

/-!
# Africa & Middle East Shared Clinical Emergency Toxicology Core

Formalizes the 7 high-mortality emergency clinical toxicology protocols characteristic of
Africa (WHO AFRO / ANPCC / AfriTox) and the Middle East & North Africa (MENATOX / WHO EMRO)
that differ fundamentally from European-only clinical toxicology rules:

1. **Organophosphate & Carbamate Pesticides (WHO / Eddleston Doubling Atropinization)**:
   - Exact rational doubling schedule (`2 → 4 → 8 → 16 mg` q3–5 min) titrated strictly to
     **clear lungs** (resolution of bronchorrhea & bronchospasm — pupil dilation alone NEVER
     terminates atropinization!), mandatory rescuer PPE & skin decontamination, no lay emesis.
2. **Aluminium Phosphide (*"habbet el-ghalla" / "rice & grain tablets"*)**:
   - **STRICT NO-WATER / NO AQUEOUS LAVAGE RULE** (moisture accelerates lethal $\text{PH}_3$
     phosphine gas release!), no milk/salt water/emesis, rescuer ventilation protection.
3. **WHO AFRO & MENA Syndromic Snakebite Envenomation + 20WBCT**:
   - Three distinct syndromes (**hemotoxic** *Echis*/*Dispholidus*/*Daboia*, **neurotoxic**
     *Dendroaspis*/*Naja*, **cytotoxic** *Bitis*/spitting *Naja*) plus **spitting-cobra venom
     ophthalmia** (immediate copious eye irrigation).
   - **20-Minute Whole Blood Clotting Test (`20WBCT`)**: unclotted blood at 20 min ALWAYS
     confirms systemic coagulopathy and mandates systemic antivenom.
   - Prohibits tourniquets, incisions, suction, and pressure-immobilization bandages for
     cytotoxic/hemotoxic vipers.
4. **Scorpion Envenomation (*Leiurus quinquestriatus*, *Androctonus*, *Parabuthus*)**:
   - Grades I–III; adrenergic storm / pulmonary oedema → **prazosin** ($\alpha_1$-blocker)
     + early species-specific **scorpion antivenom** (most effective `≤ 3 h`, contrasting
     with snake antivenom which remains effective `> 24 h`).
5. **Paraffin / Kerosene (Hydrocarbons)**:
   - Leading paediatric household ingestion in Africa & MENA: strict bans on emesis, gastric
     lavage, and activated charcoal (chemical aspiration pneumonitis!), `≥ 6 h` respiratory obs.
6. **PPD (*Paraphenylenediamine* "Black Stone" Hair Dye — Sudan / Morocco / North & East Africa)**:
   - Rapid cervicofacial angioedema → mandatory **early airway / tracheostomy readiness**
     plus rhabdomyolysis / myoglobinuria / AKI monitoring.
7. **Paraquat — Oxygen-Avoidance Safety Invariant**:
   - Supplemental oxygen is **FORBIDDEN** when `SpO₂ ≥ 90%` (oxygen accelerates free-radical
     pulmonary fibrosis!), permitted ONLY for severe hypoxaemia (`SpO₂ < 90%`).
-/

namespace ToxRules.AfricaMiddleEastCore

/-! ## 1. Organophosphate & Carbamate Pesticides — Doubling Atropinization & Dry-Lungs Endpoint -/

/-- Exact rational doubling atropine dose at step `k` (`initialMg · 2^k`, e.g. 2, 4, 8, 16 mg). -/
def atropineDoublingDoseMg (initialMg : Q) (step : Nat) : Q :=
  initialMg * (Q.ofNat 2).pow step

theorem atropine_doubling_sequence_exact :
    Q.equiv (atropineDoublingDoseMg (Q.ofNat 2) 0) (Q.ofNat 2) ∧
    Q.equiv (atropineDoublingDoseMg (Q.ofNat 2) 1) (Q.ofNat 4) ∧
    Q.equiv (atropineDoublingDoseMg (Q.ofNat 2) 2) (Q.ofNat 8) ∧
    Q.equiv (atropineDoublingDoseMg (Q.ofNat 2) 3) (Q.ofNat 16) := by
  decide

/-- Strictly monotone doubling: if `0 < initialMg`, every next step strictly exceeds the previous. -/
theorem atropine_doubling_strictly_increasing (initialMg : Q) (hpos : (0 : Q) < initialMg) (k : Nat) :
    atropineDoublingDoseMg initialMg k < atropineDoublingDoseMg initialMg (k + 1) := by
  unfold atropineDoublingDoseMg
  have hp : (0 : Q) < (Q.ofNat 2).pow k := Q.pow_pos (by decide) k
  have h1 : (0 : Int) < initialMg.num := (Q.pos_iff initialMg).mp hpos
  have h2 : (0 : Int) < ((Q.ofNat 2).pow k).num := (Q.pos_iff _).mp hp
  have hd1 : (0 : Int) < initialMg.den := Q.den_int_pos initialMg
  have hd2 : (0 : Int) < ((Q.ofNat 2).pow k).den := Q.den_int_pos _
  change (initialMg.num * ((Q.ofNat 2).pow k).num) * ((initialMg.den * (1 * ((Q.ofNat 2).pow k).den) : Nat) : Int) <
         (initialMg.num * (2 * ((Q.ofNat 2).pow k).num)) * ((initialMg.den * ((Q.ofNat 2).pow k).den : Nat) : Int)
  have hprod : 0 < (initialMg.num * ((Q.ofNat 2).pow k).num) * (initialMg.den * ((Q.ofNat 2).pow k).den) :=
    Int.mul_pos (Int.mul_pos h1 h2) (Int.mul_pos hd1 hd2)
  grind

structure OpPatientState where
  bronchorrheaOrBronchospasmPresent : Bool
  pupilsDilatedMydriasis : Bool
  heartRateBpm : Nat
  systolicBpMmHg : Nat
  deriving Repr

structure OpManagementDecision where
  urgency : Urgency
  atropinizationComplete : Bool
  continueDoublingAtropine : Bool
  rescuerPpeAndSkinDecontamRequired : Bool
  allowLayEmesis : Bool
  deriving DecidableEq, Repr, BEq

/-- WHO / Eddleston organophosphate atropinization decision:
    Full atropinization requires **clear lungs** (NO bronchorrhea/bronchospasm), HR > 80 bpm,
    and SBP > 80 mmHg. Dilated pupils (mydriasis) alone NEVER end atropinization! -/
def evaluateOpAtropinization (s : OpPatientState) : OpManagementDecision :=
  let dryLungs := !s.bronchorrheaOrBronchospasmPresent
  let complete := dryLungs && decide (80 < s.heartRateBpm) && decide (80 < s.systolicBpMmHg)
  { urgency := .emergency
    atropinizationComplete := complete
    continueDoublingAtropine := !complete
    rescuerPpeAndSkinDecontamRequired := true
    allowLayEmesis := false }

/-- **Dry-Lungs Endpoint Safety Theorem**:
    While bronchorrhea or bronchospasm persists, atropinization is NEVER complete — EVEN IF
    pupils are already dilated (`pupilsDilatedMydriasis = true`)! Rescuer PPE is always mandatory
    and lay emesis is always forbidden. -/
theorem op_atropinization_dry_lungs_dominates_mydriasis (s : OpPatientState)
    (hWetLungs : s.bronchorrheaOrBronchospasmPresent = true) :
    (evaluateOpAtropinization s).urgency = .emergency ∧
    (evaluateOpAtropinization s).atropinizationComplete = false ∧
    (evaluateOpAtropinization s).continueDoublingAtropine = true ∧
    (evaluateOpAtropinization s).rescuerPpeAndSkinDecontamRequired = true ∧
    (evaluateOpAtropinization s).allowLayEmesis = false := by
  simp [evaluateOpAtropinization, hWetLungs]

/-! ## 2. Aluminium Phosphide ("Habbet el-Ghalla" / Grain Tablets) — Strict NO-WATER Rule -/

structure AlpManagementGuidance where
  urgency : Urgency
  allowWaterOrAqueousLavage : Bool     -- ALWAYS false (water releases lethal PH3 phosphine gas!)
  allowMilkOrSaltWater : Bool          -- ALWAYS false
  allowLayEmesis : Bool                -- ALWAYS false (aspiration + PH3 off-gassing)
  rescuerVentilationAndPpeRequired : Bool
  deriving DecidableEq, Repr, BEq

def triageAluminiumPhosphide : AlpManagementGuidance :=
  { urgency := .emergency
    allowWaterOrAqueousLavage := false
    allowMilkOrSaltWater := false
    allowLayEmesis := false
    rescuerVentilationAndPpeRequired := true }

/-- **Aluminium Phosphide Strict NO-WATER Theorem**:
    Suspected AlP ingestion ALWAYS forces `Urgency.emergency`, forbids water/aqueous lavage,
    milk, salt water, and lay emesis, and requires rescuer ventilation/PPE against $\text{PH}_3$. -/
theorem alp_strict_no_water_invariants :
    triageAluminiumPhosphide.urgency = .emergency ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false ∧
    triageAluminiumPhosphide.allowMilkOrSaltWater = false ∧
    triageAluminiumPhosphide.allowLayEmesis = false ∧
    triageAluminiumPhosphide.rescuerVentilationAndPpeRequired = true := by
  decide

/-! ## 3. WHO AFRO & MENA Syndromic Snakebite Envenomation + 20WBCT -/

inductive AmeSnakebiteSyndrome where
  | hemotoxic               -- Echis (saw-scaled/carpet viper), Dispholidus (boomslang), Daboia
  | neurotoxic              -- Dendroaspis (mambas), Naja (cobras): ptosis → respiratory paralysis
  | cytotoxic               -- Bitis (puff adder), spitting cobras: swelling, blistering, necrosis
  | spittingCobraOphthalmia -- Venom spat into eyes: immediate copious water/saline irrigation
  deriving DecidableEq, Repr, BEq

structure AmeSnakebiteInput where
  syndrome : AmeSnakebiteSyndrome
  wbct20Clotted : Option Bool   -- 20-Minute Whole Blood Clotting Test (some false = unclotted!)
  descendingCranialPalsy : Bool -- Bilateral ptosis, ophthalmoplegia, dysphagia, drooling
  severeLocalOrSystemic : Bool
  deriving Repr

structure AmeSnakebiteDecision where
  urgency : Urgency
  systemicAntivenomIndicated : Bool
  immediateCopiousEyeIrrigation : Bool
  prepareEarlyAirwaySupport : Bool
  forbidTourniquetCutSuction : Bool
  forbidPressureBandage : Bool  -- Forbidden for cytotoxic & hemotoxic viper envenomation
  deriving DecidableEq, Repr, BEq

/-- Exact WHO AFRO / MENA syndromic snakebite triage. -/
def triageAmeSnakebite (inp : AmeSnakebiteInput) : AmeSnakebiteDecision :=
  let wbctUnclotted := inp.wbct20Clotted == some false
  let needAntivenom :=
    wbctUnclotted || inp.descendingCranialPalsy || inp.severeLocalOrSystemic
  let eyeIrrig := inp.syndrome == .spittingCobraOphthalmia
  let airway := (inp.syndrome == .neurotoxic) || inp.descendingCranialPalsy
  let noPressure := (inp.syndrome == .cytotoxic) || (inp.syndrome == .hemotoxic)
  { urgency := .emergency
    systemicAntivenomIndicated := needAntivenom && !eyeIrrig
    immediateCopiousEyeIrrigation := eyeIrrig
    prepareEarlyAirwaySupport := airway
    forbidTourniquetCutSuction := true
    forbidPressureBandage := noPressure }

/-- **20-Minute Whole Blood Clotting Test (20WBCT) & Syndromic Safety Theorem**:
    1. Non-clotting 20WBCT (`some false`) on a snakebite ALWAYS mandates systemic antivenom.
    2. Neurotoxic envenomation or bilateral ptosis/cranial palsy ALWAYS activates early airway prep.
    3. Spitting-cobra eye exposure ALWAYS mandates immediate copious eye irrigation.
    4. Tourniquets, cuts, and suction are ALWAYS forbidden, and pressure-immobilization bandages
       are strictly forbidden for cytotoxic and hemotoxic viper bites. -/
theorem ame_snakebite_wbct20_and_syndromic_invariants (inp : AmeSnakebiteInput) :
    (triageAmeSnakebite inp).urgency = .emergency ∧
    (triageAmeSnakebite inp).forbidTourniquetCutSuction = true ∧
    (inp.wbct20Clotted = some false → inp.syndrome ≠ .spittingCobraOphthalmia →
      (triageAmeSnakebite inp).systemicAntivenomIndicated = true) ∧
    (inp.syndrome = .neurotoxic → (triageAmeSnakebite inp).prepareEarlyAirwaySupport = true) ∧
    (inp.syndrome = .spittingCobraOphthalmia →
      (triageAmeSnakebite inp).immediateCopiousEyeIrrigation = true) ∧
    ((inp.syndrome = .cytotoxic ∨ inp.syndrome = .hemotoxic) →
      (triageAmeSnakebite inp).forbidPressureBandage = true) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro hw hne
    have hbe : (inp.syndrome == .spittingCobraOphthalmia) = false := by
      cases hs : inp.syndrome
      · decide
      · decide
      · decide
      · exact False.elim (hne hs)
    simp [triageAmeSnakebite, hw, hbe]
  · intro hn
    have hb : (AmeSnakebiteSyndrome.neurotoxic == .neurotoxic) = true := by decide
    simp [triageAmeSnakebite, hn, hb]
  · intro hs
    have hb : (AmeSnakebiteSyndrome.spittingCobraOphthalmia == .spittingCobraOphthalmia) = true := by decide
    simp [triageAmeSnakebite, hs, hb]
  · intro hc
    rcases hc with h1 | h2
    · have hb : (AmeSnakebiteSyndrome.cytotoxic == .cytotoxic) = true := by decide
      simp [triageAmeSnakebite, h1, hb]
    · have hb : (AmeSnakebiteSyndrome.hemotoxic == .hemotoxic) = true := by decide
      simp [triageAmeSnakebite, h2, hb]

/-! ## 4. Scorpion Envenomation — Prazosin ($\alpha_1$-Blocker) & Early SAV Window -/

inductive ScorpionGrade where
  | grade1LocalPainOnly
  | grade2AutonomicStorm       -- Sweating, salivation, vomiting, hypertension, tachycardia
  | grade3CardiopulmonaryShock -- Pulmonary oedema, myocarditis, shock, encephalopathy
  deriving DecidableEq, Repr, BEq

structure ScorpionDecision where
  urgency : Urgency
  prazosinIndicated : Bool
  antivenomIndicated : Bool
  withinOptimal3HourSavWindow : Bool
  deriving DecidableEq, Repr, BEq

/-- Scorpion envenomation management:
    - Grade 2 & 3 (autonomic storm / cardiopulmonary): **prazosin** + species-specific
      **scorpion antivenom** (SAV), optimal when administered within `≤ 3 h`. -/
def manageScorpionSting (g : ScorpionGrade) (hoursSinceSting : Nat) : ScorpionDecision :=
  match g with
  | .grade1LocalPainOnly =>
    { urgency := .urgent, prazosinIndicated := false, antivenomIndicated := false,
      withinOptimal3HourSavWindow := false }
  | .grade2AutonomicStorm | .grade3CardiopulmonaryShock =>
    { urgency := .emergency, prazosinIndicated := true, antivenomIndicated := true,
      withinOptimal3HourSavWindow := decide (hoursSinceSting ≤ 3) }

theorem scorpion_autonomic_storm_invariants (g : ScorpionGrade) (h : Nat) :
    Urgency.urgent ≤ (manageScorpionSting g h).urgency ∧
    ((manageScorpionSting g h).prazosinIndicated = true ↔ g ≠ .grade1LocalPainOnly) ∧
    ((manageScorpionSting g h).antivenomIndicated = true ↔ g ≠ .grade1LocalPainOnly) := by
  cases g <;> simp [manageScorpionSting] <;> decide

/-! ## 5. Paraffin / Kerosene (Hydrocarbons) — Aspiration Pneumonitis Protection -/

structure HydrocarbonGuidance where
  urgency : Urgency
  allowEmesis : Bool
  allowGastricLavage : Bool
  allowActivatedCharcoal : Bool
  minRespiratoryObsHours : Nat
  deriving DecidableEq, Repr, BEq

def triageParaffinKerosene (respiratoryDistressOrCough : Bool) : HydrocarbonGuidance :=
  { urgency := if respiratoryDistressOrCough then .emergency else .urgent
    allowEmesis := false
    allowGastricLavage := false
    allowActivatedCharcoal := false
    minRespiratoryObsHours := 6 }

theorem paraffin_kerosene_bans_emesis_lavage_and_charcoal (resp : Bool) :
    Urgency.urgent ≤ (triageParaffinKerosene resp).urgency ∧
    (resp = true → (triageParaffinKerosene resp).urgency = .emergency) ∧
    (triageParaffinKerosene resp).allowEmesis = false ∧
    (triageParaffinKerosene resp).allowGastricLavage = false ∧
    (triageParaffinKerosene resp).allowActivatedCharcoal = false ∧
    6 ≤ (triageParaffinKerosene resp).minRespiratoryObsHours := by
  cases resp <;> decide

/-! ## 6. PPD ("Black Stone" Hair Dye) — Early Airway & Rhabdomyolysis/AKI Protection -/

structure PpdGuidance where
  urgency : Urgency
  prepareEarlyAirwayOrTracheostomy : Bool  -- Rapid cervicofacial angioedema
  monitorRhabdomyolysisAndAki : Bool       -- Myoglobinuria / acute kidney injury
  allowLayEmesis : Bool
  deriving DecidableEq, Repr, BEq

def triagePpdHairDye : PpdGuidance :=
  { urgency := .emergency
    prepareEarlyAirwayOrTracheostomy := true
    monitorRhabdomyolysisAndAki := true
    allowLayEmesis := false }

theorem ppd_hair_dye_airway_and_renal_invariants :
    triagePpdHairDye.urgency = .emergency ∧
    triagePpdHairDye.prepareEarlyAirwayOrTracheostomy = true ∧
    triagePpdHairDye.monitorRhabdomyolysisAndAki = true ∧
    triagePpdHairDye.allowLayEmesis = false := by
  decide

/-! ## 7. Paraquat — Oxygen-Avoidance Safety Invariant -/

structure ParaquatGuidance where
  urgency : Urgency
  allowSupplementalOxygen : Bool  -- FORBIDDEN when SpO2 ≥ 90% (accelerates pulmonary fibrosis!)
  deriving DecidableEq, Repr, BEq

/-- Paraquat oxygen safety rule: supplemental oxygen accelerates free-radical pulmonary
    fibrosis and MUST NOT be given unless severe hypoxaemia (`SpO₂ < 90%`). -/
def triageParaquat (spo2Percent : Nat) : ParaquatGuidance :=
  { urgency := .emergency
    allowSupplementalOxygen := decide (spo2Percent < 90) }

theorem paraquat_forbids_oxygen_when_spo2_at_least_90 (spo2 : Nat) :
    (triageParaquat spo2).urgency = .emergency ∧
    (90 ≤ spo2 → (triageParaquat spo2).allowSupplementalOxygen = false) ∧
    (spo2 < 90 → (triageParaquat spo2).allowSupplementalOxygen = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hge
    have hnot : ¬ (spo2 < 90) := by omega
    simp [triageParaquat, hnot]
  · intro hlt
    simp [triageParaquat, hlt]

end ToxRules.AfricaMiddleEastCore
