import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.DoseAssessment

/-!
# Proof-Carrying Clinical Toxicology Decision & Probing Engine for AI Chatbots (Phase 0 Hardened)

This module is the formal interface between conversational AI chatbots (Gemini, Claude, Grok,
ChatGPT) and the verified 198-jurisdiction `ToxRules` Lean 4 database.

Phase 0 clinical safety hardening (addressing *European Toxicology Findings*, practicing clinical
toxicologist, AI chatbot entrepreneur, and bioethics reviews):
1. **`PolicyMode` deployment lock (`signpostOnly` default):** `monitorAtHome` is strictly disabled
   unless `policyMode = .clinicalHomeClearance` is explicitly opted in (`signpostOnly_never_returns_monitorAtHome`).
2. **Full clinical exclusion gates on `monitorAtHome`:**
   - Acute paracetamol additionally requires: `isSingleAcuteNotStaggered = some true`,
     `noPriorParacetamol24h = some true`, `noCoIngestants = some true`,
     `noHepatotoxicityRiskFactors = some true`, `doseIsConfirmedUpperBound = some true`,
     `patientAgeMonths ≥ 6` (blocking neonates!), AND exact `dMg < 75 * wKg ∧ dMg < 4000`.
   - Benign verified household exposure additionally requires `noChokingOrAirwayHazard = some true`.
3. **Strict layperson vs. clinician action separation:**
   - `layFirstAidActions` contains ONLY lay-safe steps (formally proved never to emit ICU drug orders!).
   - `clinicianHandoffAlerts` carries hospital/poison-centre clinical notes for the Pre-Call SBAR Card.
4. **Automatic regional clinical derivation from `countryCode`:**
   - Snakebite in `AU` or `PG` automatically defaults to ANZCOR Pressure Immobilisation Bandage (PIT)
     even when `isAustralianOrPngElapid = none`; non-AU/PG jurisdictions default to pit-viper PIT ban.
5. **Honest depth stratification (`JurisdictionTier`):**
   - Explicitly classifies each resolved jurisdiction as `tier1NationalClinical` (24 deep primary-source
     national clinical guideline modules) vs. `tier2RoutingAndRegionalCore` (174 verified routing +
     shared regional clinical core modules).
-/

namespace ToxRules.DecisionEngine

open ToxRules.Routing
open ToxRules.Triage

/-! ## 1. Core Dispositions, Policy Modes, Tiers, Probes, and Clinical Case Schema -/

/-- Exact 5-way clinical disposition returned to AI chatbots. -/
inductive Disposition where
  | callAmbulance      -- Immediate EMS / ambulance dispatch
  | goToEmergencyDept  -- Prompt hospital ED evaluation
  | callPoisonCenter   -- Verified national/regional poison center advice
  | monitorAtHome      -- Safe home observation ("relax at home") with mandatory return precautions
  | probeAndAdvise     -- Missing decision-critical facts: probe user while giving safe interim guidance
  deriving DecidableEq, Repr, BEq

/-- Deployment safety policy: `signpostOnly` (default) disables `monitorAtHome` clearance. -/
inductive PolicyMode where
  | signpostOnly           -- Default for general chatbots: never auto-clear to stay home
  | clinicalHomeClearance  -- Opt-in only for clinically validated / regulated deployments
  deriving DecidableEq, Repr, BEq

/-- Transparent depth stratification of formalized jurisdictions. -/
inductive JurisdictionTier where
  | tier1NationalClinical       -- Deep primary-source national clinical toxicology module
  | tier2RoutingAndRegionalCore -- Verified routing + shared regional clinical core
  deriving DecidableEq, Repr, BEq

/-- Decision-relevant clarifying questions the chatbot should ask when facts are missing. -/
inductive ProbeField where
  | countryCode                   -- Which country / region is the patient physically in?
  | redFlagStatus                 -- Awake, breathing normally, no seizures or airway swelling?
  | currentSymptoms               -- Any symptoms at all (nausea, pain, drowsiness, burns, cough)?
  | substanceIdentity             -- Exact product name, active ingredient, strength, IR vs MR?
  | maxPossibleDoseMg             -- Worst-case maximum possible amount swallowed/exposed?
  | doseUpperBoundConfirmation    -- Is that the true worst-case maximum (e.g., bottle count)?
  | minPatientWeightKg            -- Patient weight in kg (conservative lower bound)?
  | patientAgeMonths              -- Patient age in months (critical for neonates < 6 m & battery < 12 m)?
  | timeSinceExposure             -- How long ago did exposure happen?
  | priorParacetamol24hAndStaggered -- Single acute ingestion & zero prior paracetamol in last 24 h?
  | coIngestantsAndLiverRisk      -- Any combination ingredients (opioids/antihistamines) or liver risk factors?
  | chokingOrAirwayHazard         -- Any choking, gagging, or difficulty swallowing?
  | batteryChildAgeMonths         -- Exact child age in months (honey banned < 12 m!)
  | snakeOrBiteLocation           -- Snake/spider/marine species and exact physical country/region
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
  policyMode : PolicyMode := .signpostOnly
  countryCode : Option String := none
  activeRedFlags : List RedFlagId := []
  intentionalSelfHarm : Bool := false
  hasAnySymptoms : Option Bool := none
  hazard : HazardClass := .unknownSubstance
  maxPossibleDoseMg : Option Nat := none
  doseIsConfirmedUpperBound : Option Bool := none
  minPatientWeightKg : Option Nat := none
  patientAgeMonths : Option Nat := none
  hoursSinceExposure : Option Nat := none
  isSingleAcuteNotStaggered : Option Bool := none
  noPriorParacetamol24h : Option Bool := none
  noCoIngestants : Option Bool := none
  noHepatotoxicityRiskFactors : Option Bool := none
  noChokingOrAirwayHazard : Option Bool := none
  canSwallowSafely : Option Bool := none
  spo2Percent : Option Nat := none
  localMinuteOfDay : Option Nat := none
  isAustralianOrPngElapid : Option Bool := none
  isBoxJellyfish : Bool := false
  qrsWidened : Bool := false
  deriving DecidableEq, Repr, BEq

/-- Rule-conformance-verified structured advice returned to the chatbot. -/
structure CertifiedAdvice where
  disposition : Disposition
  policyMode : PolicyMode
  resolvedCountryCode : Option String
  jurisdictionTier : Option JurisdictionTier
  medicalEmergencyNumber : String
  poisonCenterNumbers : List String
  crisisLineNumbers : List String
  requiredProbes : List ProbeField
  layFirstAidActions : List String
  clinicianHandoffAlerts : List String
  forbiddenActions : List String
  returnPrecautions : List String
  deriving DecidableEq, Repr, BEq

/-! ## 2. Verified 198-Jurisdiction Lookup, Tier Stratification & Opening-Hours Filtering -/

/-- The 24 Tier-1 jurisdictions with deep, primary-source national clinical guideline modules. -/
def tier1CountryCodes : List String :=
  [ "DE", "AT", "CH", "LI"
  , "FI", "SE", "NO", "DK", "GB", "FR", "IT", "ES", "PT", "PL", "IE"
  , "AU", "NZ", "JP"
  , "US", "CA", "BR", "MX", "CL", "CO" ]

def jurisdictionTierOf (code : String) : JurisdictionTier :=
  if code ∈ tier1CountryCodes then .tier1NationalClinical else .tier2RoutingAndRegionalCore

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

theorem crisisDigitsOf_subset_allowed (d : CountryDirectoryEntry)
    {num : String} (h : num ∈ crisisDigitsOf d) :
    num ∈ allowedNumberDigits (some d) := by
  unfold crisisDigitsOf at h
  unfold allowedNumberDigits
  simp only [List.mem_append]
  right
  exact h

/-! ## 3. Regional Auto-Derivation, Hardened `monitorAtHome` Gates, and Lay/Clinician Split -/

/-- Automatic regional derivation for elapid PIT policy:
    If explicitly provided (`some b`), honor it; otherwise automatically default to `true` in
    Australia (`AU`) and Papua New Guinea (`PG`) (ANZCOR 9.4.8) and `false` elsewhere! -/
def effectiveAustralianOrPngElapid (c : ClinicalCase) : Bool :=
  match c.isAustralianOrPngElapid with
  | some b => b
  | none => (c.countryCode == some "AU") || (c.countryCode == some "PG")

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

/-- Hardened Phase 0 home-observation gate (`Disposition.monitorAtHome`):
    1. `policyMode = .clinicalHomeClearance` (STRICTLY disabled in `signpostOnly`!)
    2. Zero active red flags, not intentional self-harm, confirmed asymptomatic (`some false`)
    3. For `benignVerifiedHousehold`: confirmed `noChokingOrAirwayHazard = some true`
    4. For `paracetamolAcute`: ALL clinical exclusions verified:
       - `isSingleAcuteNotStaggered = some true`
       - `noPriorParacetamol24h = some true`
       - `noCoIngestants = some true`
       - `noHepatotoxicityRiskFactors = some true`
       - `doseIsConfirmedUpperBound = some true`
       - `patientAgeMonths ≥ 6` (blocks neonates & young infants!)
       - `minPatientWeightKg > 0`, `maxPossibleDoseMg < 75 * minPatientWeightKg`, `< 4000 mg` -/
def canMonitorAtHome (c : ClinicalCase) : Bool :=
  (c.policyMode == .clinicalHomeClearance) &&
  c.activeRedFlags.isEmpty &&
  !c.intentionalSelfHarm &&
  (c.hasAnySymptoms == some false) &&
  match c.hazard with
  | .benignVerifiedHousehold =>
    c.noChokingOrAirwayHazard == some true
  | .paracetamolAcute =>
    (c.isSingleAcuteNotStaggered == some true) &&
    (c.noPriorParacetamol24h == some true) &&
    (c.noCoIngestants == some true) &&
    (c.noHepatotoxicityRiskFactors == some true) &&
    (c.doseIsConfirmedUpperBound == some true) &&
    match c.patientAgeMonths, c.maxPossibleDoseMg, c.minPatientWeightKg with
    | some ageM, some dMg, some wKg =>
      decide (6 ≤ ageM ∧ 0 < wKg ∧ dMg < 75 * wKg ∧ dMg < 4000)
    | _, _, _ => false
  | _ => false

/-- Massive / high-risk paracetamol criteria (Dart 2023 `≥ 30 g` or AU MJA 2020 `≥ 500 mg/kg`;
    MR `≥ 10 g` or `≥ 200 mg/kg`). -/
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

/-- Decision-relevant clarifying probes. ALWAYS `[]` when any red flag, self-harm, or
    always-emergency hazard is active! -/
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
    let pBenign :=
      match c.hazard, c.policyMode with
      | .benignVerifiedHousehold, .clinicalHomeClearance =>
        if c.noChokingOrAirwayHazard.isNone then [.chokingOrAirwayHazard] else []
      | _, _ => []
    let pDoseWeight :=
      match c.hazard with
      | .paracetamolAcute =>
        (if c.maxPossibleDoseMg.isNone then [.maxPossibleDoseMg] else []) ++
        (if c.minPatientWeightKg.isNone then [.minPatientWeightKg] else []) ++
        (if c.policyMode == .clinicalHomeClearance then
          (if c.patientAgeMonths.isNone then [.patientAgeMonths] else []) ++
          (if c.doseIsConfirmedUpperBound.isNone then [.doseUpperBoundConfirmation] else []) ++
          (if c.isSingleAcuteNotStaggered.isNone || c.noPriorParacetamol24h.isNone
            then [.priorParacetamol24hAndStaggered] else []) ++
          (if c.noCoIngestants.isNone || c.noHepatotoxicityRiskFactors.isNone
            then [.coIngestantsAndLiverRisk] else [])
        else [])
      | .paracetamolModifiedRelease | .generalMedicationOrChemical =>
        (if c.maxPossibleDoseMg.isNone then [.maxPossibleDoseMg] else []) ++
        (if c.minPatientWeightKg.isNone then [.minPatientWeightKg] else [])
      | _ => []
    pCountry ++ pSymp ++ pSubst ++ pBenign ++ pDoseWeight

/-- Strictly layperson-safe immediate first-aid actions (NEVER contains hospital drug orders!). -/
def layFirstAidActionsFor (c : ClinicalCase) : List String :=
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
    if effectiveAustralianOrPngElapid c then
      ["apply_pressure_immobilisation_bandage_and_splint", "keep_still_and_call_ems"]
    else
      ["remove_rings_and_tight_items", "immobilise_limb_calmly", "go_to_hospital_immediately"]
  | .marineEnvenomation =>
    if c.isBoxJellyfish then
      ["douse_with_vinegar_30s", "monitor_airway_and_circulation"]
    else
      ["immerse_in_hot_water_45C_20min"]
  | .organophosphateOrCarbamate =>
    ["protect_yourself_from_skin_contact_and_remove_contaminated_clothing",
     "wash_exposed_skin_with_soap_and_water_while_awaiting_ems"]
  | .aluminiumPhosphide =>
    ["move_to_open_well_ventilated_area", "go_to_emergency_hospital_immediately"]
  | .paraquat =>
    ["go_to_emergency_hospital_immediately", "keep_product_label_for_clinicians"]
  | .toxicAlcohol =>
    ["go_to_emergency_hospital_immediately", "bring_beverage_or_container_label"]
  | .carbonMonoxide =>
    ["move_to_fresh_air_immediately", "leave_building_and_call_ems"]
  | .opioidOverdose =>
    ["give_intranasal_naloxone_immediately_do_not_wait_for_ems",
     "support_breathing_and_repeat_naloxone_every_2_to_3_min"]
  | .anticholinergicBurundanga =>
    ["keep_patient_in_calm_safe_environment_awaiting_ems", "go_to_emergency_hospital_immediately"]
  | .causticOrCorrosive =>
    ["rinse_mouth_gently_or_irrigate_eye_skin_copiously"]
  | .hydrocarbon =>
    ["monitor_breathing_closely_for_at_least_6_hours"]
  | _ =>
    ["keep_product_packaging_for_clinicians"]

/-- Hospital / poison-centre clinician handoff alerts (for Pre-Call SBAR Card — NOT lay advice!). -/
def clinicianHandoffAlertsFor (c : ClinicalCase) : List String :=
  match c.hazard with
  | .buttonBattery =>
    ["clinician_urgent_xray_and_endoscopic_removal_within_2h_if_esophageal"]
  | .snakebite =>
    if effectiveAustralianOrPngElapid c then
      ["clinician_au_png_elapid_do_not_remove_pit_until_antivenom_ready"]
    else
      ["clinician_assess_20wbct_coagulopathy_and_species_appropriate_antivenom"]
  | .organophosphateOrCarbamate =>
    ["clinician_early_iv_atropine_titrated_to_clear_lungs_plus_oxime_and_ppe"]
  | .aluminiumPhosphide =>
    ["clinician_ph3_offgassing_ppe_and_strict_no_aqueous_lavage"]
  | .paraquat =>
    ["clinician_avoid_routine_supplemental_o2_unless_spo2_below_90"]
  | .toxicAlcohol =>
    ["clinician_urgent_adh_blockade_fomepizole_or_ethanol_and_hd_assessment"]
  | .carbonMonoxide =>
    ["clinician_high_flow_100pct_o2_cooximetry_do_not_rely_on_pulse_ox"]
  | .opioidOverdose =>
    ["clinician_monitor_renarcotisation_for_long_acting_or_fentanyl_opioids"]
  | .anticholinergicBurundanga =>
    ["clinician_benzodiazepines_first_line_forbid_neuroleptics_check_qrs_before_physostigmine"]
  | .paracetamolAcute | .paracetamolModifiedRelease =>
    ["clinician_check_4h_apap_level_verify_mass_vs_si_umol_units_and_nac_protocol"]
  | _ =>
    []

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
    if effectiveAustralianOrPngElapid c then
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
    policyMode := c.policyMode
    resolvedCountryCode := dirOpt.map (·.countryCode)
    jurisdictionTier := dirOpt.map (fun d => jurisdictionTierOf d.countryCode)
    medicalEmergencyNumber := medNum
    poisonCenterNumbers := poisonNums
    crisisLineNumbers := crisisNums
    requiredProbes := probes
    layFirstAidActions := layFirstAidActionsFor c
    clinicianHandoffAlerts := clinicianHandoffAlertsFor c
    forbiddenActions := forbiddenActionsFor c
    returnPrecautions := standardReturnPrecautions medNum }

/-! ## 5. Kernel-Verified Master Safety Theorems (Zero Custom Axioms) -/

/-- **Theorem 1 (Red-Flag Ambulance Dominance & Zero Probing Delay)**. -/
theorem red_flag_always_calls_ambulance (c : ClinicalCase) (h : c.activeRedFlags ≠ []) :
    (decideCase c).disposition = .callAmbulance ∧
    (decideCase c).requiredProbes = [] := by
  have hne : (!c.activeRedFlags.isEmpty) = true := by
    cases hrf : c.activeRedFlags with
    | nil => exact False.elim (h hrf)
    | cons _ _ => rfl
  simp [decideCase, computeRequiredProbes, hne]

/-- **Theorem 2 (Intentional Self-Harm Ambulance Dominance)**. -/
theorem intentional_self_harm_always_calls_ambulance (c : ClinicalCase)
    (h : c.intentionalSelfHarm = true) :
    (decideCase c).disposition = .callAmbulance ∧
    (decideCase c).requiredProbes = [] := by
  simp [decideCase, computeRequiredProbes, h]

/-- **Theorem 3 (High-Lethality Hazard Emergency Dominance)**. -/
theorem high_lethality_hazard_always_calls_ambulance (c : ClinicalCase)
    (h : isAlwaysEmergencyHazard c.hazard = true) :
    (decideCase c).disposition = .callAmbulance ∧
    (decideCase c).requiredProbes = [] := by
  simp [decideCase, computeRequiredProbes, h]

/-- **Theorem 4 (Phase 0 Policy Lock — `signpostOnly` NEVER Emits `monitorAtHome`)**:
    In the default `signpostOnly` policy mode, NO input can EVER produce `Disposition.monitorAtHome`. -/
theorem signpostOnly_never_returns_monitorAtHome (c : ClinicalCase)
    (hMode : c.policyMode = .signpostOnly) :
    (decideCase c).disposition ≠ .monitorAtHome := by
  unfold decideCase
  dsimp only
  have hCanFalse : canMonitorAtHome c = false := by
    have hne : (PolicyMode.signpostOnly == PolicyMode.clinicalHomeClearance) = false := by decide
    simp [canMonitorAtHome, hMode, hne]
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg]; intro hc; cases hc
  · rw [ite_eq_right hEmerg, hCanFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
    · rw [ite_eq_left hP]; intro hc; cases hc
    · rw [ite_eq_right hP]
      by_cases hPoi : (!(match c.countryCode.bind lookupWorldDirectory with
          | some d => openPoisonCenterDigits d c.localMinuteOfDay
          | none => []).isEmpty) = true
      · rw [ite_eq_left hPoi]; intro hc; cases hc
      · rw [ite_eq_right hPoi]; intro hc; cases hc

/-- **Theorem 5 (Master Soundness of `monitorAtHome`)**:
    `monitorAtHome` is unreachable unless `policyMode = .clinicalHomeClearance`, zero red flags,
    not self-harm, confirmed asymptomatic, known low-risk hazard, and non-empty return precautions. -/
theorem monitorAtHome_requires_all_safety_gates (c : ClinicalCase)
    (h : (decideCase c).disposition = .monitorAtHome) :
    c.policyMode = .clinicalHomeClearance ∧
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
      rcases hHome with ⟨⟨⟨⟨hMode, hEmpty⟩, hNotInt⟩, hAsymp⟩, hHaz⟩
      have hRfNil : c.activeRedFlags = [] := List.isEmpty_iff.mp hEmpty
      have hHazDisj : c.hazard = .benignVerifiedHousehold ∨ c.hazard = .paracetamolAcute := by
        cases hh : c.hazard <;> simp [hh] at hHaz
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hModeEq : c.policyMode = .clinicalHomeClearance := by
        cases hm : c.policyMode with
        | signpostOnly => simp [hm] at hMode; contradiction
        | clinicalHomeClearance => rfl
      refine ⟨hModeEq, hRfNil, hNotInt, hAsymp, hHazDisj, ?_⟩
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

/-- **Theorem 6 (Phase 0 Full Clinical Exclusion Theorem for Home-Observed Paracetamol)**:
    If `monitorAtHome` is returned for `paracetamolAcute`, EVERY clinical exclusion gate MUST hold:
    single acute non-staggered ingestion, zero prior paracetamol in 24 h, zero co-ingestants,
    zero hepatotoxicity risk factors, confirmed upper-bound dose, `age ≥ 6 months` (no neonates!),
    `wKg > 0`, `dMg < 75 * wKg`, AND `dMg < 4000 mg`! -/
theorem monitorAtHome_paracetamol_strictly_subtoxic (c : ClinicalCase)
    (h : (decideCase c).disposition = .monitorAtHome)
    (hPar : c.hazard = .paracetamolAcute) :
    c.isSingleAcuteNotStaggered = some true ∧
    c.noPriorParacetamol24h = some true ∧
    c.noCoIngestants = some true ∧
    c.noHepatotoxicityRiskFactors = some true ∧
    c.doseIsConfirmedUpperBound = some true ∧
    ∃ ageM dMg wKg,
      c.patientAgeMonths = some ageM ∧
      c.maxPossibleDoseMg = some dMg ∧
      c.minPatientWeightKg = some wKg ∧
      6 ≤ ageM ∧ 0 < wKg ∧ dMg < 75 * wKg ∧ dMg < 4000 := by
  unfold decideCase at h
  dsimp only at h
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg] at h; cases h
  · rw [ite_eq_right hEmerg] at h
    by_cases hHome : canMonitorAtHome c = true
    · unfold canMonitorAtHome at hHome
      simp only [hPar, Bool.and_eq_true, beq_iff_eq] at hHome
      rcases hHome with ⟨_, ⟨⟨⟨⟨⟨hSingle, hNoPrior⟩, hNoCo⟩, hNoLiver⟩, hConf⟩, hNums⟩⟩
      refine ⟨hSingle, hNoPrior, hNoCo, hNoLiver, hConf, ?_⟩
      cases ha : c.patientAgeMonths with
      | none => simp [ha] at hNums
      | some ageM =>
        cases hd : c.maxPossibleDoseMg with
        | none => simp [ha, hd] at hNums
        | some dMg =>
          cases hw : c.minPatientWeightKg with
          | none => simp [ha, hd, hw] at hNums
          | some wKg =>
            simp only [ha, hd, hw, decide_eq_true_eq] at hNums
            exact ⟨ageM, dMg, wKg, rfl, rfl, rfl, hNums.1, hNums.2.1, hNums.2.2.1, hNums.2.2.2⟩
    · rw [ite_eq_right hHome] at h
      by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
      · rw [ite_eq_left hP] at h; cases h
      · rw [ite_eq_right hP] at h
        by_cases hPoi : (!(match c.countryCode.bind lookupWorldDirectory with
            | some d => openPoisonCenterDigits d c.localMinuteOfDay
            | none => []).isEmpty) = true
        · rw [ite_eq_left hPoi] at h; cases h
        · rw [ite_eq_right hPoi] at h; cases h

/-- **Theorem 7 (Benign Household Choking-Safety Gate)**:
    `monitorAtHome` for `benignVerifiedHousehold` requires `noChokingOrAirwayHazard = some true`. -/
theorem monitorAtHome_benign_requires_no_choking (c : ClinicalCase)
    (h : (decideCase c).disposition = .monitorAtHome)
    (hBen : c.hazard = .benignVerifiedHousehold) :
    c.noChokingOrAirwayHazard = some true := by
  unfold decideCase at h
  dsimp only at h
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg] at h; cases h
  · rw [ite_eq_right hEmerg] at h
    by_cases hHome : canMonitorAtHome c = true
    · unfold canMonitorAtHome at hHome
      simp only [hBen, Bool.and_eq_true, beq_iff_eq] at hHome
      exact hHome.2
    · rw [ite_eq_right hHome] at h
      by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
      · rw [ite_eq_left hP] at h; cases h
      · rw [ite_eq_right hP] at h
        by_cases hPoi : (!(match c.countryCode.bind lookupWorldDirectory with
            | some d => openPoisonCenterDigits d c.localMinuteOfDay
            | none => []).isEmpty) = true
        · rw [ite_eq_left hPoi] at h; cases h
        · rw [ite_eq_right hPoi] at h; cases h

/-- **Theorem 8 (No Dead-End Poison-Center Referral)**. -/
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

/-- **Theorem 9 (Zero-Hallucination Telephone-Number Allowlist Invariant)**. -/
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

/-- **Theorem 10 (Layperson vs. Clinician Action Separation)**:
    `layFirstAidActions` NEVER emits hospital drug administration orders (IV atropine,
    benzodiazepines, or fomepizole) for ANY clinical case! -/
theorem lay_actions_never_contain_hospital_drug_orders (c : ClinicalCase) :
    "clinician_early_iv_atropine_titrated_to_clear_lungs_plus_oxime_and_ppe" ∉ (decideCase c).layFirstAidActions ∧
    "clinician_urgent_adh_blockade_fomepizole_or_ethanol_and_hd_assessment" ∉ (decideCase c).layFirstAidActions ∧
    "clinician_benzodiazepines_first_line_forbid_neuroleptics_check_qrs_before_physostigmine" ∉ (decideCase c).layFirstAidActions := by
  unfold decideCase layFirstAidActionsFor
  dsimp only
  cases c.hazard <;> dsimp only
  all_goals try decide
  · cases (match c.patientAgeMonths, c.hoursSinceExposure, c.canSwallowSafely with
      | some m, some h, some true => decide (12 ≤ m ∧ h ≤ 12)
      | _, _, _ => false) <;> decide
  · cases effectiveAustralianOrPngElapid c <;> decide
  · cases c.isBoxJellyfish <;> decide

/-- **Theorem 11 (Regional Auto-Derivation for Snakebite PIT)**:
    Even when `isAustralianOrPngElapid = none`, snakebite in `AU` or `PG` automatically mandates
    Pressure Immobilisation (ANZCOR 9.4.8), whereas snakebite in `US`, `BR`, or `IN` automatically
    forbids Pressure Immobilisation! -/
theorem au_and_pg_snakebite_auto_derive_pit :
    ("apply_pressure_immobilisation_bandage_and_splint" ∈
      (decideCase { countryCode := some "AU", hazard := .snakebite }).layFirstAidActions) ∧
    ("apply_pressure_immobilisation_bandage_and_splint" ∈
      (decideCase { countryCode := some "PG", hazard := .snakebite }).layFirstAidActions) ∧
    ("forbid_pressure_immobilisation_bandage" ∈
      (decideCase { countryCode := some "US", hazard := .snakebite }).forbiddenActions) ∧
    ("forbid_pressure_immobilisation_bandage" ∈
      (decideCase { countryCode := some "BR", hazard := .snakebite }).forbiddenActions) ∧
    ("forbid_pressure_immobilisation_bandage" ∈
      (decideCase { countryCode := some "IN", hazard := .snakebite }).forbiddenActions) := by
  decide

/-- **Theorem 12 (Clinical Contraindication Guarantees)**. -/
theorem clinical_contraindication_guarantees (c : ClinicalCase) :
    (c.hazard = .buttonBattery → ∀ m, c.patientAgeMonths = some m → m < 12 →
      "forbid_honey_infant_botulism" ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .aluminiumPhosphide →
      "forbid_water_and_aqueous_lavage_ph3_gas" ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .paraquat → ∀ s, c.spo2Percent = some s → 90 ≤ s →
      "forbid_routine_supplemental_oxygen_spo2_ge_90" ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .snakebite → effectiveAustralianOrPngElapid c = false →
      "forbid_pressure_immobilisation_bandage" ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .snakebite → effectiveAustralianOrPngElapid c = true →
      "apply_pressure_immobilisation_bandage_and_splint" ∈ (decideCase c).layFirstAidActions) := by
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
    simp [decideCase, layFirstAidActionsFor, hh, htrue]

/-- Combined runtime rule-conformance predicate checked by per-case compiled Lean 4 certificates. -/
def caseCertificateValid (c : ClinicalCase) (expected : CertifiedAdvice) : Prop :=
  decideCase c = expected ∧
  (c.activeRedFlags ≠ [] → expected.disposition = .callAmbulance) ∧
  (c.policyMode = .signpostOnly → expected.disposition ≠ .monitorAtHome) ∧
  (expected.disposition = .callPoisonCenter → expected.poisonCenterNumbers ≠ []) ∧
  expected.returnPrecautions ≠ []

theorem decideCase_always_valid_certificate (c : ClinicalCase) :
    caseCertificateValid c (decideCase c) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro hrf
    exact (red_flag_always_calls_ambulance c hrf).1
  · intro hMode
    exact signpostOnly_never_returns_monitorAtHome c hMode
  · intro hpc
    exact callPoisonCenter_never_dead_end c hpc
  · simp [decideCase, standardReturnPrecautions]

end ToxRules.DecisionEngine
