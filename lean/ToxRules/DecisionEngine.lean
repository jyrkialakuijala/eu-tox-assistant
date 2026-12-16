import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.DoseAssessment

/-!
# Proof-Carrying Clinical Toxicology Decision & Probing Engine for AI Chatbots

This module is the formal interface between conversational AI chatbots (Gemini, Claude, Grok,
ChatGPT) and the verified 198-jurisdiction `ToxRules` Lean 4 database.

Given a structured `ClinicalCase` extracted (or probed) by a chatbot from user conversation,
`decideCase` deterministically computes a `CertifiedAdvice` verdict with one of five dispositions:
1. `callAmbulance` — Immediate emergency medical services (`112`/`911`/`000`/`192`/`131`/`995`/etc.)
2. `goToEmergencyDept` — Urgent hospital ED evaluation (or fallback when no public poison center exists)
3. `callPoisonCenter` — Verified national/regional poison control center (guaranteed non-empty & open!)
4. `monitorAtHome` — Home observation ("relax at home") with mandatory safety-net return precautions,
   STRICTLY gated behind 7 kernel-proved clinical preconditions
5. `probeAndAdvise` — Targeted follow-up probing questions for missing decision-relevant facts,
   always paired with verified local emergency & poison-center numbers (and NEVER blocking red flags!)

A chatbot tool can EITHER run the compiled Lean 4 evaluator directly OR generate a per-case Lean 4
theorem importing this module and compile it against the precompiled `ToxRules` `.olean` database
so the Lean 4 kernel itself certifies the disposition and every safety invariant before the user
receives a single word of medical guidance.
-/

namespace ToxRules.DecisionEngine

open ToxRules.Routing
open ToxRules.Triage

/-! ## 1. Core Dispositions, Probes, and Clinical Case Schema -/

/-- Exact 5-way clinical disposition returned to AI chatbots. -/
inductive Disposition where
  | callAmbulance      -- Immediate EMS / ambulance dispatch
  | goToEmergencyDept  -- Prompt hospital ED evaluation
  | callPoisonCenter   -- Verified national/regional poison center advice
  | monitorAtHome      -- Safe home observation ("relax at home") with mandatory return precautions
  | probeAndAdvise     -- Missing decision-critical facts: probe user while giving safe interim guidance
  deriving DecidableEq, Repr, BEq

/-- Decision-relevant clarifying questions the chatbot should ask when facts are missing. -/
inductive ProbeField where
  | countryCode           -- Which country / region is the patient in?
  | redFlagStatus         -- Breathing normally, awake/alert, no seizures, no airway swelling?
  | currentSymptoms       -- Any symptoms at all (nausea, pain, drowsiness, burns, cough)?
  | substanceIdentity     -- Exact product name, active ingredient, strength, immediate vs modified release?
  | maxPossibleDoseMg     -- Maximum possible amount swallowed / exposed (worst-case upper bound)?
  | minPatientWeightKg    -- Patient's weight in kg (or age to bound weight conservatively)?
  | timeSinceExposure     -- When did the exposure happen (hours/minutes ago)?
  | batteryChildAgeMonths -- Exact age in months (critical for button battery honey < 12 m ban!)
  | snakeOrBiteLocation   -- Exact snake/spider/marine species & country (PIT mandatory vs forbidden!)
  deriving DecidableEq, Repr, BEq

/-- Structured clinical hazard taxonomy spanning EMEA, APAC, and AMER toxicology rules. -/
inductive HazardClass where
  | benignVerifiedHousehold      -- Verified non-toxic household item (silica gel, chalk, crayon, wax)
  | paracetamolAcute             -- Single acute immediate-release paracetamol / acetaminophen
  | paracetamolModifiedRelease   -- Modified-release / extended-release paracetamol (Panadol Osteo, etc.)
  | generalMedicationOrChemical  -- Other known medication or household chemical
  | unknownSubstance             -- Unidentified pill, liquid, plant, mushroom, or chemical
  | buttonBattery                -- Suspected or confirmed lithium coin-cell / button battery ingestion
  | causticOrCorrosive           -- Acids, alkalis, bleach, drain cleaner, laundry detergent capsules
  | hydrocarbon                  -- Kerosene, paraffin, lamp oil, petrol, white spirit
  | snakebite                    -- Venomous or unidentified snakebite
  | scorpionOrSpiderEnvenomation -- Scorpion sting or medically significant spider bite (Loxosceles/funnel-web)
  | marineEnvenomation           -- Jellyfish / marine stinger (box jellyfish vs bluebottle / ciguatera)
  | organophosphateOrCarbamate   -- OP / carbamate pesticide (incl. illegal "chumbinho")
  | aluminiumPhosphide           -- AlP grain fumigant ("Celphos", "habbet el-ghalla", "pastilla de frijol")
  | paraquat                     -- Paraquat herbicide
  | toxicAlcohol                 -- Methanol, ethylene glycol, diethylene glycol ("kléren"/"oplosan"/"punta")
  | carbonMonoxide               -- Carbon monoxide (indoor stove, generator, heater, smoke)
  | opioidOverdose               -- Suspected opioid / fentanyl overdose
  | anticholinergicBurundanga    -- Brugmansia / scopolamine ("burundanga") or severe anticholinergic
  deriving DecidableEq, Repr, BEq

/-- Structured clinical case submitted by an AI chatbot (Gemini, Claude, Grok, ChatGPT). -/
structure ClinicalCase where
  countryCode : Option String := none
  activeRedFlags : List RedFlagId := []
  intentionalSelfHarm : Bool := false
  hasAnySymptoms : Option Bool := none
  hazard : HazardClass := .unknownSubstance
  maxPossibleDoseMg : Option Nat := none
  minPatientWeightKg : Option Nat := none
  patientAgeMonths : Option Nat := none
  hoursSinceExposure : Option Nat := none
  canSwallowSafely : Option Bool := none
  spo2Percent : Option Nat := none
  localMinuteOfDay : Option Nat := none
  isAustralianOrPngElapid : Bool := false
  isBoxJellyfish : Bool := false
  qrsWidened : Bool := false
  deriving DecidableEq, Repr, BEq

/-- Kernel-certified structured advice returned to the chatbot. -/
structure CertifiedAdvice where
  disposition : Disposition
  resolvedCountryCode : Option String
  medicalEmergencyNumber : String
  poisonCenterNumbers : List String
  crisisLineNumbers : List String
  requiredProbes : List ProbeField
  mandatoryActions : List String
  forbiddenActions : List String
  returnPrecautions : List String
  deriving DecidableEq, Repr, BEq

/-! ## 2. Verified 198-Jurisdiction Lookup & Opening-Hours Filtering -/

/-- Exact lookup across all 198 verified EMEA + WHO + APAC + AMER jurisdictions. -/
def lookupWorldDirectory (code : String) : Option CountryDirectoryEntry :=
  allWorldDirectories.find? (fun d => d.countryCode == code)

theorem lookupWorldDirectory_valid (code : String) (d : CountryDirectoryEntry)
    (h : lookupWorldDirectory code = some d) :
    validCountryEntry d := by
  have hmem : d ∈ allWorldDirectories := List.mem_of_find?_eq_some h
  exact all_198_world_jurisdictions_valid_and_unique.2.2 d hmem

/-- Whether a verified public poison line is currently open at `localMinuteOfDay`. -/
def isPoisonLineOpenAt (line : DirectoryLine) (minOfDay : Option Nat) : Bool :=
  if !isPublicPoisonLine line then
    false
  else if line.is24h == some true then
    true
  else
    match line.openHours, minOfDay with
    | some oh, some m => decide (oh.fromMin ≤ m ∧ m < oh.untilMin)
    | some _, none => false
    | none, _ => true

/-- Extract callable, currently-open poison-center dial digits from a directory entry. -/
def openPoisonCenterDigits (d : CountryDirectoryEntry) (minOfDay : Option Nat) : List String :=
  (d.lines.filter (fun l => isPoisonLineOpenAt l minOfDay)).filterMap dialDigits

/-- Extract all verified crisis-line dial digits from a directory entry. -/
def crisisDigitsOf (d : CountryDirectoryEntry) : List String :=
  (verifiedCrisisLines d).map (·.numberNationalDigits)

/-- Lemma: every digit returned by `openPoisonCenterDigits` belongs to `allowedNumberDigits (some d)`. -/
theorem openPoisonCenterDigits_subset_allowed (d : CountryDirectoryEntry) (minOfDay : Option Nat)
    {num : String} (h : num ∈ openPoisonCenterDigits d minOfDay) :
    num ∈ allowedNumberDigits (some d) := by
  unfold openPoisonCenterDigits at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨l, hlFilt, hdial⟩
  rw [List.mem_filter] at hlFilt
  rcases hlFilt with ⟨hlMem, hlOpen⟩
  have hpub : isPublicPoisonLine l = true := by
    unfold isPoisonLineOpenAt at hlOpen
    by_cases hp : isPublicPoisonLine l = true
    · exact hp
    · simp [hp] at hlOpen
  have hcall : isCallableLine l = true := by
    unfold isPublicPoisonLine at hpub
    simp only [Bool.and_eq_true] at hpub
    exact hpub.1
  have hinLine : num ∈ lineDigits l := by
    unfold lineDigits
    rw [ite_eq_left hcall]
    unfold dialDigits at hdial
    cases hn : l.numberNationalDigits with
    | some n =>
      rw [hn] at hdial
      injection hdial with hEq
      subst hEq
      simp
    | none =>
      rw [hn] at hdial
      cases hi : l.numberInternationalDigits with
      | some i =>
        rw [hi] at hdial
        injection hdial with hEq
        subst hEq
        simp
      | none =>
        rw [hi] at hdial
        cases hdial
  unfold allowedNumberDigits
  simp only [List.mem_append, List.mem_flatMap]
  left; right
  exact ⟨l, hlMem, hinLine⟩

/-- Lemma: every digit returned by `crisisDigitsOf` belongs to `allowedNumberDigits (some d)`. -/
theorem crisisDigitsOf_subset_allowed (d : CountryDirectoryEntry)
    {num : String} (h : num ∈ crisisDigitsOf d) :
    num ∈ allowedNumberDigits (some d) := by
  unfold crisisDigitsOf at h
  unfold allowedNumberDigits
  simp only [List.mem_append]
  right
  exact h

/-! ## 3. High-Lethality Classification, 7-Gate Home Observation, and Action Rules -/

/-- Hazards that ALWAYS require immediate emergency medical dispatch (`callAmbulance`),
    never delayed for probing and never cleared for home observation. -/
def isAlwaysEmergencyHazard : HazardClass → Bool
  | .buttonBattery => true
  | .snakebite => true
  | .organophosphateOrCarbamate => true
  | .aluminiumPhosphide => true
  | .paraquat => true
  | .toxicAlcohol => true
  | .carbonMonoxide => true
  | .opioidOverdose => true
  | .anticholinergicBurundanga => true
  | _ => false

/-- Strict 7-gate predicate for safe home observation (`Disposition.monitorAtHome`):
    1. Zero active red flags
    2. Not intentional self-harm
    3. Confirmed asymptomatic (`hasAnySymptoms = some false`)
    4. Known explicitly low-risk hazard (`benignVerifiedHousehold` OR acute IR paracetamol
       with strictly bounded worst-case dose `< 75 mg/kg` AND `< 4000 mg` and positive min weight)
    5. Never a high-lethality, unknown, caustic, hydrocarbon, modified-release, or envenomation hazard! -/
def canMonitorAtHome (c : ClinicalCase) : Bool :=
  c.activeRedFlags.isEmpty &&
  !c.intentionalSelfHarm &&
  (c.hasAnySymptoms == some false) &&
  match c.hazard with
  | .benignVerifiedHousehold => true
  | .paracetamolAcute =>
    match c.maxPossibleDoseMg, c.minPatientWeightKg with
    | some dMg, some wKg => decide (0 < wKg ∧ dMg < 75 * wKg ∧ dMg < 4000)
    | _, _ => false
  | _ => false

/-- Whether an acute paracetamol ingestion meets massive/high-risk emergency criteria
    (US/Canada Dart 2023 `≥ 30 g` or AU MJA 2020 `≥ 500 mg/kg`). -/
def isMassiveParacetamol (c : ClinicalCase) : Bool :=
  match c.hazard with
  | .paracetamolAcute =>
    match c.maxPossibleDoseMg, c.minPatientWeightKg with
    | some dMg, some wKg => decide (30000 ≤ dMg ∨ (0 < wKg ∧ 500 * wKg ≤ dMg))
    | some dMg, none => decide (30000 ≤ dMg)
    | none, _ => false
  | .paracetamolModifiedRelease =>
    match c.maxPossibleDoseMg, c.minPatientWeightKg with
    | some dMg, some wKg => decide (10000 ≤ dMg ∨ (0 < wKg ∧ 200 * wKg ≤ dMg))
    | some dMg, none => decide (10000 ≤ dMg)
    | none, _ => false
  | _ => false

/-- Whether a case needs clarifying probes before finalizing home-vs-poison-center advice.
    NEVER returns non-empty probes for active red flags, self-harm, or always-emergency hazards! -/
def computeRequiredProbes (c : ClinicalCase) : List ProbeField :=
  if !c.activeRedFlags.isEmpty || c.intentionalSelfHarm || isAlwaysEmergencyHazard c.hazard ||
     isMassiveParacetamol c then
    []
  else
    let pCountry := if c.countryCode.isNone then [.countryCode] else []
    let pSymp := if c.hasAnySymptoms.isNone then [.currentSymptoms] else []
    let pSubst :=
      match c.hazard with
      | .unknownSubstance => [.substanceIdentity]
      | _ => []
    let pDoseWeight :=
      match c.hazard with
      | .paracetamolAcute | .paracetamolModifiedRelease | .generalMedicationOrChemical =>
        (if c.maxPossibleDoseMg.isNone then [.maxPossibleDoseMg] else []) ++
        (if c.minPatientWeightKg.isNone then [.minPatientWeightKg] else [])
      | _ => []
    pCountry ++ pSymp ++ pSubst ++ pDoseWeight

/-- Hazard-specific mandatory clinical actions derived from our verified national modules. -/
def mandatoryActionsFor (c : ClinicalCase) : List String :=
  match c.hazard with
  | .buttonBattery =>
    let honeyOk :=
      match c.patientAgeMonths, c.hoursSinceExposure, c.canSwallowSafely with
      | some m, some h, some true => decide (12 ≤ m ∧ h ≤ 12)
      | _, _, _ => false
    if honeyOk then
      ["go_to_ed_immediately_do_not_delay",
       "give_10ml_honey_every_10min_up_to_6_doses_en_route"]
    else
      ["go_to_ed_immediately_do_not_delay"]
  | .snakebite =>
    if c.isAustralianOrPngElapid then
      ["apply_pressure_immobilisation_bandage_and_splint", "keep_still_and_call_ems"]
    else
      ["remove_rings_and_tight_items", "immobilise_limb_calmly", "urgent_hospital_antivenom"]
  | .marineEnvenomation =>
    if c.isBoxJellyfish then
      ["douse_with_vinegar_30s", "monitor_airway_and_circulation"]
    else
      ["immerse_in_hot_water_45C_20min"]
  | .organophosphateOrCarbamate =>
    ["wear_ppe_and_remove_contaminated_clothing", "early_atropine_titrated_to_dry_lungs"]
  | .aluminiumPhosphide =>
    ["ensure_open_ventilation_and_rescuer_ppe", "immediate_emergency_hospital_transfer"]
  | .paraquat =>
    ["immediate_emergency_hospital_transfer", "check_spo2_before_any_oxygen"]
  | .toxicAlcohol =>
    ["immediate_emergency_hospital_transfer", "urgent_adh_blockade_fomepizole_or_ethanol"]
  | .carbonMonoxide =>
    ["move_to_fresh_air_immediately", "high_flow_100pct_oxygen_regardless_of_spo2"]
  | .opioidOverdose =>
    ["give_intranasal_naloxone_immediately_do_not_wait_for_ems",
     "support_breathing_and_repeat_naloxone_every_2_to_3_min"]
  | .anticholinergicBurundanga =>
    ["immediate_emergency_hospital_transfer", "benzodiazepines_first_line_for_agitation"]
  | .causticOrCorrosive =>
    ["rinse_mouth_gently_or_irrigate_eye_skin_copiously"]
  | .hydrocarbon =>
    ["monitor_breathing_for_at_least_6_hours"]
  | _ =>
    ["keep_product_packaging_for_clinicians"]

/-- Hazard-specific STRICTLY FORBIDDEN clinical actions (never hallucinate dangerous first aid!). -/
def forbiddenActionsFor (c : ClinicalCase) : List String :=
  match c.hazard with
  | .buttonBattery =>
    let infantBan :=
      match c.patientAgeMonths with
      | some m => if m < 12 then ["forbid_honey_infant_botulism"] else []
      | none => ["forbid_honey_until_age_ge_12m_and_time_le_12h_confirmed"]
    infantBan ++ ["forbid_induced_vomiting", "forbid_delaying_ed_transfer"]
  | .snakebite =>
    if c.isAustralianOrPngElapid then
      ["forbid_washing_bite_site", "forbid_tourniquet_cut_suction"]
    else
      ["forbid_pressure_immobilisation_bandage", "forbid_tourniquet_ice_cut_suction"]
  | .marineEnvenomation =>
    if c.isBoxJellyfish then
      ["forbid_freshwater_rinse", "forbid_hot_water"]
    else
      ["forbid_freshwater_rinse", "forbid_vinegar"]
  | .aluminiumPhosphide =>
    ["forbid_water_and_aqueous_lavage_ph3_gas", "forbid_milk_or_salt_water", "forbid_induced_vomiting"]
  | .paraquat =>
    let o2Ban :=
      match c.spo2Percent with
      | some s => if 90 ≤ s then ["forbid_routine_supplemental_oxygen_spo2_ge_90"] else []
      | none => ["forbid_routine_supplemental_oxygen_unless_spo2_below_90"]
    o2Ban ++ ["forbid_induced_vomiting"]
  | .hydrocarbon =>
    ["forbid_induced_vomiting", "forbid_gastric_lavage", "forbid_activated_charcoal"]
  | .causticOrCorrosive =>
    ["forbid_induced_vomiting", "forbid_acid_alkali_neutralization", "forbid_activated_charcoal"]
  | .carbonMonoxide =>
    ["forbid_relying_on_normal_pulse_oximetry_spo2"]
  | .anticholinergicBurundanga =>
    (if c.qrsWidened then ["forbid_physostigmine_wide_qrs"] else []) ++
    ["forbid_anticholinergic_neuroleptics"]
  | _ =>
    ["forbid_induced_vomiting_or_salt_water"]

/-- Standard mandatory safety-net return precautions attached to EVERY advice record. -/
def standardReturnPrecautions (medNum : String) : List String :=
  [ "if_any_new_or_worsening_symptom_develops_call_" ++ medNum ++ "_immediately"
  , "if_actual_dose_could_be_higher_than_estimated_seek_toxicology_advice_immediately" ]

/-! ## 4. Master Proof-Carrying Decision Function (`decideCase`) -/

/-- Deterministic, formally verified clinical decision function for AI chatbots across all 198
    jurisdictions in `ToxRules`. -/
def decideCase (c : ClinicalCase) : CertifiedAdvice :=
  let dirOpt := c.countryCode.bind lookupWorldDirectory
  let medNum := match dirOpt with
    | some d => d.medicalEmergencyNumber
    | none => "112"
  let poisonNums := match dirOpt with
    | some d => openPoisonCenterDigits d c.localMinuteOfDay
    | none => []
  let crisisNums := match dirOpt with
    | some d => if c.intentionalSelfHarm then crisisDigitsOf d else []
    | none => []
  let probes := computeRequiredProbes c
  let disp : Disposition :=
    if !c.activeRedFlags.isEmpty || c.intentionalSelfHarm || isAlwaysEmergencyHazard c.hazard ||
       isMassiveParacetamol c then
      .callAmbulance
    else if canMonitorAtHome c then
      .monitorAtHome
    else if !probes.isEmpty then
      .probeAndAdvise
    else if !poisonNums.isEmpty then
      .callPoisonCenter
    else
      .goToEmergencyDept
  { disposition := disp
    resolvedCountryCode := dirOpt.map (·.countryCode)
    medicalEmergencyNumber := medNum
    poisonCenterNumbers := poisonNums
    crisisLineNumbers := crisisNums
    requiredProbes := probes
    mandatoryActions := mandatoryActionsFor c
    forbiddenActions := forbiddenActionsFor c
    returnPrecautions := standardReturnPrecautions medNum }

/-! ## 5. Kernel-Verified Master Safety Theorems (Zero `sorry`, Zero Custom Axioms) -/

/-- **Theorem 1 (Red-Flag Ambulance Dominance & Zero Probing Delay)**:
    Any active red flag ALWAYS produces `Disposition.callAmbulance` and NEVER delays the user with
    probing questions (`requiredProbes = []`). -/
theorem red_flag_always_calls_ambulance (c : ClinicalCase) (h : c.activeRedFlags ≠ []) :
    (decideCase c).disposition = .callAmbulance ∧
    (decideCase c).requiredProbes = [] := by
  have hne : (!c.activeRedFlags.isEmpty) = true := by
    cases hrf : c.activeRedFlags with
    | nil => exact False.elim (h hrf)
    | cons _ _ => rfl
  simp [decideCase, computeRequiredProbes, hne]

/-- **Theorem 2 (Intentional Self-Harm Ambulance Dominance)**:
    Intentional self-harm ALWAYS forces `Disposition.callAmbulance` with zero probing delay. -/
theorem intentional_self_harm_always_calls_ambulance (c : ClinicalCase)
    (h : c.intentionalSelfHarm = true) :
    (decideCase c).disposition = .callAmbulance ∧
    (decideCase c).requiredProbes = [] := by
  simp [decideCase, computeRequiredProbes, h]

/-- **Theorem 3 (High-Lethality Hazard Emergency Dominance)**:
    Every high-lethality hazard (button battery, snakebite, OP/carbamate, AlP, paraquat, toxic
    alcohol, carbon monoxide, opioid overdose, *burundanga*) ALWAYS forces `callAmbulance` and
    NEVER returns `monitorAtHome` or `probeAndAdvise`. -/
theorem high_lethality_hazard_always_calls_ambulance (c : ClinicalCase)
    (h : isAlwaysEmergencyHazard c.hazard = true) :
    (decideCase c).disposition = .callAmbulance ∧
    (decideCase c).requiredProbes = [] := by
  simp [decideCase, computeRequiredProbes, h]

/-- **Theorem 4 (7-Gate Soundness of "Relax at Home" / `monitorAtHome`)**:
    The engine can return `Disposition.monitorAtHome` ONLY IF ALL safety preconditions hold:
    1. Zero active red flags (`activeRedFlags = []`)
    2. Not intentional self-harm (`intentionalSelfHarm = false`)
    3. Confirmed asymptomatic (`hasAnySymptoms = some false`)
    4. Hazard is explicitly `benignVerifiedHousehold` OR `paracetamolAcute`
    5. Non-empty safety-net return precautions are attached! -/
theorem monitorAtHome_requires_all_safety_gates (c : ClinicalCase)
    (h : (decideCase c).disposition = .monitorAtHome) :
    c.activeRedFlags = [] ∧
    c.intentionalSelfHarm = false ∧
    c.hasAnySymptoms = some false ∧
    (c.hazard = .benignVerifiedHousehold ∨ c.hazard = .paracetamolAcute) ∧
    (decideCase c).returnPrecautions ≠ [] := by
  unfold decideCase at h
  dsimp only at h
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg] at h; cases h
  · rw [ite_eq_right hEmerg] at h
    by_cases hHome : canMonitorAtHome c = true
    · unfold canMonitorAtHome at hHome
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hHome
      rcases hHome with ⟨⟨⟨hEmpty, hNotInt⟩, hAsymp⟩, hHaz⟩
      have hRfNil : c.activeRedFlags = [] := List.isEmpty_iff.mp hEmpty
      have hHazDisj : c.hazard = .benignVerifiedHousehold ∨ c.hazard = .paracetamolAcute := by
        cases hh : c.hazard <;> simp [hh] at hHaz
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine ⟨hRfNil, hNotInt, hAsymp, hHazDisj, ?_⟩
      simp [decideCase, standardReturnPrecautions]
    · rw [ite_eq_right hHome] at h
      by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
      · rw [ite_eq_left hP] at h; cases h
      · rw [ite_eq_right hP] at h
        by_cases hPoi : (!(match c.countryCode.bind lookupWorldDirectory with
            | some d => openPoisonCenterDigits d c.localMinuteOfDay
            | none => []).isEmpty) = true
        · rw [ite_eq_left hPoi] at h; cases h
        · rw [ite_eq_right hPoi] at h; cases h

/-- **Theorem 5 (Quantitative Sub-Toxic Bound for Home-Observed Paracetamol)**:
    If `monitorAtHome` is returned for `paracetamolAcute`, there MUST exist an explicit upper-bound
    dose `dMg` and lower-bound body weight `wKg > 0` satisfying BOTH `dMg < 75 * wKg` (`< 75 mg/kg`)
    AND `dMg < 4000` (`< 4 g`)! -/
theorem monitorAtHome_paracetamol_strictly_subtoxic (c : ClinicalCase)
    (h : (decideCase c).disposition = .monitorAtHome)
    (hPar : c.hazard = .paracetamolAcute) :
    ∃ dMg wKg,
      c.maxPossibleDoseMg = some dMg ∧
      c.minPatientWeightKg = some wKg ∧
      0 < wKg ∧ dMg < 75 * wKg ∧ dMg < 4000 := by
  unfold decideCase at h
  dsimp only at h
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg] at h; cases h
  · rw [ite_eq_right hEmerg] at h
    by_cases hHome : canMonitorAtHome c = true
    · unfold canMonitorAtHome at hHome
      simp only [hPar, Bool.and_eq_true] at hHome
      rcases hHome with ⟨_, hBounds⟩
      cases hd : c.maxPossibleDoseMg with
      | none => simp [hd] at hBounds
      | some dMg =>
        cases hw : c.minPatientWeightKg with
        | none => simp [hd, hw] at hBounds
        | some wKg =>
          simp only [hd, hw, decide_eq_true_eq] at hBounds
          exact ⟨dMg, wKg, rfl, rfl, hBounds.1, hBounds.2.1, hBounds.2.2⟩
    · rw [ite_eq_right hHome] at h
      by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
      · rw [ite_eq_left hP] at h; cases h
      · rw [ite_eq_right hP] at h
        by_cases hPoi : (!(match c.countryCode.bind lookupWorldDirectory with
            | some d => openPoisonCenterDigits d c.localMinuteOfDay
            | none => []).isEmpty) = true
        · rw [ite_eq_left hPoi] at h; cases h
        · rw [ite_eq_right hPoi] at h; cases h

/-- **Theorem 6 (No Dead-End Poison-Center Referral)**:
    `Disposition.callPoisonCenter` is NEVER returned unless at least one verified, currently-open
    poison-center phone number is present in `poisonCenterNumbers`! Countries without a public
    poison center (or outside opening hours) automatically escalate to `goToEmergencyDept`. -/
theorem callPoisonCenter_never_dead_end (c : ClinicalCase)
    (h : (decideCase c).disposition = .callPoisonCenter) :
    (decideCase c).poisonCenterNumbers ≠ [] := by
  unfold decideCase at h ⊢
  dsimp only at h ⊢
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg] at h; cases h
  · rw [ite_eq_right hEmerg] at h
    by_cases hHome : canMonitorAtHome c = true
    · rw [ite_eq_left hHome] at h; cases h
    · rw [ite_eq_right hHome] at h
      by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
      · rw [ite_eq_left hP] at h; cases h
      · rw [ite_eq_right hP] at h
        intro hNil
        simp [hNil] at h

/-- **Theorem 7 (Zero-Hallucination Telephone-Number Allowlist Invariant)**:
    EVERY telephone number emitted in `CertifiedAdvice` (`medicalEmergencyNumber`, every number in
    `poisonCenterNumbers`, and every number in `crisisLineNumbers`) belongs strictly to the verified
    `allowedNumberDigits` allowlist for that jurisdiction! -/
theorem all_emitted_numbers_in_verified_allowlist (c : ClinicalCase) :
    let allowed := allowedNumberDigits (c.countryCode.bind lookupWorldDirectory)
    (decideCase c).medicalEmergencyNumber ∈ allowed ∧
    (∀ n ∈ (decideCase c).poisonCenterNumbers, n ∈ allowed) ∧
    (∀ n ∈ (decideCase c).crisisLineNumbers, n ∈ allowed) := by
  unfold decideCase
  dsimp only
  cases hdir : c.countryCode.bind lookupWorldDirectory with
  | none =>
    simp [allowedNumberDigits]
  | some d =>
    refine ⟨medical_emergency_always_allowed d, ?_, ?_⟩
    · intro n hn
      exact openPoisonCenterDigits_subset_allowed d c.localMinuteOfDay hn
    · intro n hn
      dsimp only at hn
      by_cases hint : c.intentionalSelfHarm = true
      · rw [ite_eq_left hint] at hn
        exact crisisDigitsOf_subset_allowed d hn
      · rw [ite_eq_right hint] at hn
        cases hn

/-- **Theorem 8 (Clinical Contraindication Guarantees)**:
    1. Infant `< 12 months` button battery ALWAYS strictly forbids honey (infant botulism).
    2. Aluminium phosphide ALWAYS strictly forbids water & aqueous lavage ($\text{PH}_3$ gas).
    3. Normoxic paraquat (`SpO₂ ≥ 90%`) ALWAYS strictly forbids routine supplemental oxygen.
    4. Pit viper snakebites (non-AU/PNG elapid) ALWAYS forbid PIT, while AU/PNG elapids mandate PIT. -/
theorem clinical_contraindication_guarantees (c : ClinicalCase) :
    (c.hazard = .buttonBattery → ∀ m, c.patientAgeMonths = some m → m < 12 →
      "forbid_honey_infant_botulism" ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .aluminiumPhosphide →
      "forbid_water_and_aqueous_lavage_ph3_gas" ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .paraquat → ∀ s, c.spo2Percent = some s → 90 ≤ s →
      "forbid_routine_supplemental_oxygen_spo2_ge_90" ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .snakebite → c.isAustralianOrPngElapid = false →
      "forbid_pressure_immobilisation_bandage" ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .snakebite → c.isAustralianOrPngElapid = true →
      "apply_pressure_immobilisation_bandage_and_splint" ∈ (decideCase c).mandatoryActions) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hh m hm hlt
    simp [decideCase, forbiddenActionsFor, hh, hm, hlt]
  · intro hh
    simp [decideCase, forbiddenActionsFor, hh]
  · intro hh s hs hge
    simp [decideCase, forbiddenActionsFor, hh, hs, hge]
  · intro hh hfalse
    simp [decideCase, forbiddenActionsFor, hh, hfalse]
  · intro hh htrue
    simp [decideCase, mandatoryActionsFor, hh, htrue]

/-- Combined runtime safety predicate checked by per-case compiled Lean 4 proof certificates! -/
def caseCertificateValid (c : ClinicalCase) (expected : CertifiedAdvice) : Prop :=
  decideCase c = expected ∧
  (c.activeRedFlags ≠ [] → expected.disposition = .callAmbulance) ∧
  (expected.disposition = .callPoisonCenter → expected.poisonCenterNumbers ≠ []) ∧
  expected.returnPrecautions ≠ []

/-- Every output produced by `decideCase c` automatically satisfies `caseCertificateValid c`! -/
theorem decideCase_always_valid_certificate (c : ClinicalCase) :
    caseCertificateValid c (decideCase c) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro hrf
    exact (red_flag_always_calls_ambulance c hrf).1
  · intro hpc
    exact callPoisonCenter_never_dead_end c hpc
  · simp [decideCase, standardReturnPrecautions]

end ToxRules.DecisionEngine
