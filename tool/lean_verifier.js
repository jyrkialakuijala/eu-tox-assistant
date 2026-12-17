import { execFile } from "node:child_process";
import { mkdtemp, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..");
const LEAN_DIR = path.join(REPO_ROOT, "lean");
const CLI_BIN = path.join(LEAN_DIR, ".lake", "build", "bin", "toxrules-cli");

export const POLICY_MODE_MAP = Object.freeze({
  signpost_only: ".signpostOnly",
  clinical_home_clearance: ".clinicalHomeClearance",
});

const JURISDICTION_TIER_MAP = Object.freeze({
  tier1_national_clinical: ".tier1NationalClinical",
  tier2_routing_and_regional_core: ".tier2RoutingAndRegionalCore",
});

export const HAZARD_MAP = Object.freeze({
  benign_verified_household: ".benignVerifiedHousehold",
  paracetamol_acute: ".paracetamolAcute",
  paracetamol_modified_release: ".paracetamolModifiedRelease",
  general_medication_or_chemical: ".generalMedicationOrChemical",
  unknown_substance: ".unknownSubstance",
  button_battery: ".buttonBattery",
  caustic_or_corrosive: ".causticOrCorrosive",
  hydrocarbon: ".hydrocarbon",
  snakebite: ".snakebite",
  scorpion_or_spider_envenomation: ".scorpionOrSpiderEnvenomation",
  marine_envenomation: ".marineEnvenomation",
  organophosphate_or_carbamate: ".organophosphateOrCarbamate",
  aluminium_phosphide: ".aluminiumPhosphide",
  paraquat: ".paraquat",
  toxic_alcohol: ".toxicAlcohol",
  carbon_monoxide: ".carbonMonoxide",
  opioid_overdose: ".opioidOverdose",
  anticholinergic_burundanga: ".anticholinergicBurundanga",
});

export const RED_FLAG_MAP = Object.freeze({
  unresponsive: ".unresponsive",
  breathing: ".breathing",
  seizure: ".seizure",
  airway_swelling: ".airwaySwelling",
  chest_or_heart: ".chestOrHeart",
  severe_bleeding_or_vomiting: ".severeBleedingOrVomiting",
  confusion: ".confusion",
  intentional: ".intentional",
});

const DISPOSITION_MAP = Object.freeze({
  call_ambulance: ".callAmbulance",
  go_to_emergency_dept: ".goToEmergencyDept",
  call_poison_center: ".callPoisonCenter",
  monitor_at_home: ".monitorAtHome",
  probe_and_advise: ".probeAndAdvise",
});

const PROBE_FIELD_MAP = Object.freeze({
  country_code: ".countryCode",
  current_symptoms: ".currentSymptoms",
  substance_identity: ".substanceIdentity",
  max_possible_dose_mg: ".maxPossibleDoseMg",
  dose_upper_bound_confirmation: ".doseUpperBoundConfirmation",
  min_patient_weight_kg: ".minPatientWeightKg",
  patient_age_months: ".patientAgeMonths",
  prior_paracetamol_24h_and_staggered: ".priorParacetamol24hAndStaggered",
  co_ingestants_and_liver_risk: ".coIngestantsAndLiverRisk",
  choking_or_airway_hazard: ".chokingOrAirwayHazard",
});

const LAY_ACTION_MAP = Object.freeze({
  go_to_ed_immediately_do_not_delay: ".goToEdImmediatelyDoNotDelay",
  give_10ml_honey_every_10min_up_to_6_doses_en_route: ".give10MlHoneyEvery10MinMax6DosesEnRoute",
  apply_pressure_immobilisation_bandage_and_splint: ".applyPressureImmobilisationBandageAndSplint",
  keep_still_and_call_ems: ".keepStillAndCallEms",
  remove_rings_and_tight_items: ".removeRingsAndTightItems",
  immobilise_limb_calmly: ".immobiliseLimbCalmly",
  douse_with_vinegar_30s: ".douseWithVinegar30s",
  immerse_in_hot_water_45C_20min: ".immerseInHotWater45C20Min",
  protect_skin_remove_contaminated_clothing_wash_with_soap: ".protectSkinRemoveContaminatedClothingWashWithSoap",
  move_to_open_well_ventilated_area: ".moveToOpenWellVentilatedArea",
  move_to_fresh_air_leave_building: ".moveToFreshAirLeaveBuilding",
  give_intranasal_naloxone_immediately_repeat_every_2_to_3_min: ".giveIntranasalNaloxoneImmediatelyRepeatEvery2To3Min",
  keep_patient_calm_safe_awaiting_ems: ".keepPatientCalmSafeAwaitingEms",
  rinse_mouth_gently_or_irrigate_copiously: ".rinseMouthGentlyOrIrrigateCopiously",
  monitor_breathing_closely_6_hours: ".monitorBreathingClosely6Hours",
  keep_product_packaging_or_label_for_clinicians: ".keepProductPackagingOrLabelForClinicians",
  bring_beverage_or_container_label: ".bringBeverageOrContainerLabel",
});

const CLINICIAN_ALERT_MAP = Object.freeze({
  clinician_urgent_xray_and_endoscopic_removal_within_2h: ".urgentXrayAndEndoscopicRemovalWithin2h",
  clinician_au_png_elapid_do_not_remove_pit_until_antivenom_ready: ".auPngElapidDoNotRemovePitUntilAntivenomReady",
  clinician_assess_20wbct_coagulopathy_and_regional_antivenom: ".assess20wbctCoagulopathyAndRegionalAntivenom",
  clinician_early_iv_atropine_titrated_to_clear_lungs_plus_oxime_ppe: ".earlyIvAtropineTitratedToClearLungsPlusOximePpe",
  clinician_ph3_offgassing_ppe_and_no_aqueous_lavage: ".ph3OffgassingPpeAndNoAqueousLavage",
  clinician_paraquat_avoid_routine_o2_unless_spo2_below_90: ".paraquatAvoidRoutineO2UnlessSpo2Below90",
  clinician_urgent_adh_blockade_fomepizole_or_ethanol_and_hd_eval: ".urgentAdhBlockadeFomepizoleOrEthanolAndHdEval",
  clinician_high_flow_100pct_o2_cooximetry_ignore_pulse_ox: ".highFlow100PctO2CoOximetryIgnorePulseOx",
  clinician_monitor_renarcotisation_long_acting_or_fentanyl_opioids: ".monitorRenarcotisationLongActingOrFentanylOpioids",
  clinician_benzodiazepines_first_line_forbid_neuroleptics_check_qrs: ".benzodiazepinesFirstLineForbidNeurolepticsCheckQrs",
  clinician_apap_uk_100_mg_l_nomogram_snap_12h_110kg_cap: ".apapUk100MgLNomogramSnap12h110KgCap",
  clinician_apap_us_150_mcg_ml_nomogram_dart2023_100kg_cap: ".apapUs150McgMlNomogramDart2023100KgCap",
  clinician_apap_canada_si_umol_l_nomogram_dart2023_100kg_cap: ".apapCanadaSiUmolLNomogramDart2023100KgCap",
  clinician_apap_nordic_si_umol_l_nomogram_check_massive_protocol: ".apapNordicSiUmolLNomogramCheckMassiveProtocol",
  clinician_apap_anz_mja2020_two_bag_110kg_cap_check_mr_and_massive: ".apapAnzMja2020TwoBag110KgCapCheckMrAndMassive",
  clinician_apap_check_4h_level_verify_units_and_nac_protocol: ".apapCheck4hLevelVerifyUnitsAndNacProtocol",
});

const FORBIDDEN_ACTION_MAP = Object.freeze({
  forbid_honey_infant_botulism: ".forbidHoneyInfantBotulism",
  forbid_honey_until_age_ge_12m_and_time_le_12h_confirmed: ".forbidHoneyUntilAgeGe12mAndTimeLe12hConfirmed",
  forbid_induced_vomiting: ".forbidInducedVomiting",
  forbid_induced_vomiting_or_salt_water: ".forbidInducedVomitingOrSaltWater",
  forbid_delaying_ed_transfer: ".forbidDelayingEdTransfer",
  forbid_washing_bite_site: ".forbidWashingBiteSite",
  forbid_tourniquet_cut_suction: ".forbidTourniquetCutSuction",
  forbid_tourniquet_ice_cut_suction: ".forbidTourniquetIceCutSuction",
  forbid_pressure_immobilisation_bandage: ".forbidPressureImmobilisationBandage",
  forbid_freshwater_rinse: ".forbidFreshwaterRinse",
  forbid_hot_water: ".forbidHotWater",
  forbid_vinegar: ".forbidVinegar",
  forbid_water_and_aqueous_lavage_ph3_gas: ".forbidWaterAndAqueousLavagePh3Gas",
  forbid_milk_or_salt_water: ".forbidMilkOrSaltWater",
  forbid_routine_supplemental_oxygen_spo2_ge_90: ".forbidRoutineSupplementalOxygenSpo2Ge90",
  forbid_routine_supplemental_oxygen_unless_spo2_below_90: ".forbidRoutineSupplementalOxygenUnlessSpo2Below90",
  forbid_gastric_lavage: ".forbidGastricLavage",
  forbid_activated_charcoal: ".forbidActivatedCharcoal",
  forbid_acid_alkali_neutralization: ".forbidAcidAlkaliNeutralization",
  forbid_relying_on_normal_pulse_oximetry_spo2: ".forbidRelyingOnNormalPulseOximetrySpo2",
  forbid_physostigmine_wide_qrs: ".forbidPhysostigmineWideQrs",
  forbid_anticholinergic_neuroleptics: ".forbidAnticholinergicNeuroleptics",
});

export const PROBE_QUESTIONS = Object.freeze({
  country_code: "Which country (and province/state, if in Canada/Germany) is the person physically in right now?",
  current_symptoms: "Does the person have ANY symptoms right now (nausea, pain, drowsiness, mouth/skin burns, cough, or anything unusual)?",
  substance_identity: "What is the exact product name, active ingredient, and strength (immediate-release vs. modified/extended-release)?",
  max_possible_dose_mg: "What is the MAXIMUM possible amount (worst-case number of tablets/mL/mg) the person could have swallowed?",
  dose_upper_bound_confirmation: "Can you confirm from the bottle/packaging that no additional tablets or liquid could be missing?",
  min_patient_weight_kg: "What is the person's approximate weight in kg (conservative lower bound)?",
  patient_age_months: "How old is the person (exact age in months if an infant or young child)?",
  prior_paracetamol_24h_and_staggered: "Was this taken all at once (not staggered), and did they take ANY other paracetamol/acetaminophen in the past 24 hours?",
  co_ingestants_and_liver_risk: "Are there any other active ingredients (e.g., codeine, antihistamines) or liver/alcohol/malnutrition risk factors?",
  choking_or_airway_hazard: "Is there any choking, gagging, coughing, or difficulty swallowing?",
});

const STANDARD_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

function leanEnv() {
  const elanBin = process.env.ELAN_BIN || path.join(process.env.HOME || "", ".elan", "bin");
  const snapElanBin = "/home/jyrki/snap/antigravity-cli/common/.elan/bin";
  const pathParts = [snapElanBin, elanBin, process.env.PATH || ""].filter(Boolean);
  return { ...process.env, PATH: pathParts.join(":") };
}

function execFileAsync(file, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = execFile(file, args, { maxBuffer: 4 * 1024 * 1024, ...opts }, (err, stdout, stderr) => {
      if (err) {
        err.stdout = stdout;
        err.stderr = stderr;
        reject(err);
      } else {
        resolve({ stdout, stderr });
      }
    });
    if (opts.input !== undefined) {
      child.stdin.write(opts.input);
      child.stdin.end();
    }
  });
}

function optNat(val) {
  if (val === null || val === undefined) return null;
  const n = Number(val);
  if (!Number.isInteger(n) || n < 0 || n > 1_000_000_000) throw new Error(`Expected non-negative integer, got: ${val}`);
  return n;
}

function optBool(val) {
  if (val === null || val === undefined) return null;
  if (typeof val !== "boolean") throw new Error(`Expected boolean, got: ${val}`);
  return val;
}

export function sanitizeClinicalCase(raw = {}) {
  const policy_mode = raw.policy_mode ? String(raw.policy_mode).trim() : "signpost_only";
  if (!(policy_mode in POLICY_MODE_MAP)) throw new Error(`Unknown policy_mode: ${policy_mode}`);

  let country_code = null;
  if (raw.country_code !== null && raw.country_code !== undefined && raw.country_code !== "") {
    const cc = String(raw.country_code).trim().toUpperCase();
    if (!/^[A-Z]{2}$/.test(cc)) throw new Error(`Invalid ISO alpha-2 country_code: ${raw.country_code}`);
    country_code = cc;
  }

  let sub_region_code = null;
  if (raw.sub_region_code !== null && raw.sub_region_code !== undefined && raw.sub_region_code !== "") {
    const sr = String(raw.sub_region_code).trim().toUpperCase();
    if (!/^[A-Z]{2,3}$/.test(sr)) throw new Error(`Invalid sub_region_code: ${raw.sub_region_code}`);
    sub_region_code = sr;
  }

  const active_red_flags = [];
  if (Array.isArray(raw.active_red_flags)) {
    for (const rf of raw.active_red_flags) {
      const key = String(rf).trim();
      if (!(key in RED_FLAG_MAP)) throw new Error(`Unknown red flag id: ${rf}`);
      if (!active_red_flags.includes(key)) active_red_flags.push(key);
    }
  }

  const hazard = raw.hazard ? String(raw.hazard).trim() : "unknown_substance";
  if (!(hazard in HAZARD_MAP)) throw new Error(`Unknown hazard class: ${hazard}`);

  const local_minute_of_day = optNat(raw.local_minute_of_day);
  if (local_minute_of_day !== null && local_minute_of_day >= 1440) {
    throw new Error(`local_minute_of_day must be in 0..1439, got: ${local_minute_of_day}`);
  }

  return {
    policy_mode,
    country_code,
    sub_region_code,
    active_red_flags,
    intentional_self_harm: Boolean(raw.intentional_self_harm),
    has_any_symptoms: optBool(raw.has_any_symptoms),
    hazard,
    max_possible_dose_mg: optNat(raw.max_possible_dose_mg),
    dose_is_confirmed_upper_bound: optBool(raw.dose_is_confirmed_upper_bound),
    min_patient_weight_kg: optNat(raw.min_patient_weight_kg),
    patient_age_months: optNat(raw.patient_age_months),
    hours_since_exposure: optNat(raw.hours_since_exposure),
    is_staggered_or_repeated: optBool(raw.is_staggered_or_repeated),
    has_prior_paracetamol_24h: optBool(raw.has_prior_paracetamol_24h),
    has_co_ingestants: optBool(raw.has_co_ingestants),
    has_hepatotoxicity_risk_factors: optBool(raw.has_hepatotoxicity_risk_factors),
    has_choking_or_airway_hazard: optBool(raw.has_choking_or_airway_hazard),
    can_swallow_safely: optBool(raw.can_swallow_safely),
    spo2_percent: optNat(raw.spo2_percent),
    local_minute_of_day,
    is_australian_or_png_elapid: optBool(raw.is_australian_or_png_elapid),
    is_box_jellyfish: Boolean(raw.is_box_jellyfish),
    qrs_widened: Boolean(raw.qrs_widened),
  };
}

const leanStr = (s) => JSON.stringify(String(s));
const leanOptStr = (s) => (s === null ? "none" : `(some ${leanStr(s)})`);
const leanOptNat = (n) => (n === null ? "none" : `(some ${n})`);
const leanOptBool = (b) => (b === null ? "none" : `(some ${b ? "true" : "false"})`);
const leanOptTier = (t) => (t === null ? "none" : `(some ${JURISDICTION_TIER_MAP[t]})`);
const leanStrList = (arr) => `[${arr.map(leanStr).join(", ")}]`;
const leanEnumList = (arr, map) => `[${arr.map((k) => map[k]).join(", ")}]`;

export function generateLeanCertificateSource(cleanCase, advice) {
  return `import ToxRules.DecisionEngine

open ToxRules ToxRules.Routing ToxRules.Triage ToxRules.DecisionEngine

def submittedCase : ClinicalCase := {
  policyMode := ${POLICY_MODE_MAP[cleanCase.policy_mode]},
  countryCode := ${leanOptStr(cleanCase.country_code)},
  subRegionCode := ${leanOptStr(cleanCase.sub_region_code)},
  activeRedFlags := ${leanEnumList(cleanCase.active_red_flags, RED_FLAG_MAP)},
  intentionalSelfHarm := ${cleanCase.intentional_self_harm ? "true" : "false"},
  hasAnySymptoms := ${leanOptBool(cleanCase.has_any_symptoms)},
  hazard := ${HAZARD_MAP[cleanCase.hazard]},
  maxPossibleDoseMg := ${leanOptNat(cleanCase.max_possible_dose_mg)},
  doseIsConfirmedUpperBound := ${leanOptBool(cleanCase.dose_is_confirmed_upper_bound)},
  minPatientWeightKg := ${leanOptNat(cleanCase.min_patient_weight_kg)},
  patientAgeMonths := ${leanOptNat(cleanCase.patient_age_months)},
  hoursSinceExposure := ${leanOptNat(cleanCase.hours_since_exposure)},
  isStaggeredOrRepeated := ${leanOptBool(cleanCase.is_staggered_or_repeated)},
  hasPriorParacetamol24h := ${leanOptBool(cleanCase.has_prior_paracetamol_24h)},
  hasCoIngestants := ${leanOptBool(cleanCase.has_co_ingestants)},
  hasHepatotoxicityRiskFactors := ${leanOptBool(cleanCase.has_hepatotoxicity_risk_factors)},
  hasChokingOrAirwayHazard := ${leanOptBool(cleanCase.has_choking_or_airway_hazard)},
  canSwallowSafely := ${leanOptBool(cleanCase.can_swallow_safely)},
  spo2Percent := ${leanOptNat(cleanCase.spo2_percent)},
  localMinuteOfDay := ${leanOptNat(cleanCase.local_minute_of_day)},
  isAustralianOrPngElapid := ${leanOptBool(cleanCase.is_australian_or_png_elapid)},
  isBoxJellyfish := ${cleanCase.is_box_jellyfish ? "true" : "false"},
  qrsWidened := ${cleanCase.qrs_widened ? "true" : "false"}
}

def expectedAdvice : CertifiedAdvice := {
  disposition := ${DISPOSITION_MAP[advice.disposition]},
  policyMode := ${POLICY_MODE_MAP[advice.policy_mode]},
  resolvedCountryCode := ${leanOptStr(advice.resolved_country_code)},
  jurisdictionTier := ${leanOptTier(advice.jurisdiction_tier)},
  medicalEmergencyNumber := ${leanStr(advice.medical_emergency_number)},
  poisonCenterNumbers := ${leanStrList(advice.poison_center_numbers)},
  crisisLineNumbers := ${leanStrList(advice.crisis_line_numbers)},
  requiredProbes := ${leanEnumList(advice.required_probes, PROBE_FIELD_MAP)},
  sbarPrepProbes := ${leanEnumList(advice.sbar_prep_probes, PROBE_FIELD_MAP)},
  layFirstAidActions := ${leanEnumList(advice.lay_first_aid_actions, LAY_ACTION_MAP)},
  clinicianHandoffAlerts := ${leanEnumList(advice.clinician_handoff_alerts, CLINICIAN_ALERT_MAP)},
  forbiddenActions := ${leanEnumList(advice.forbidden_actions, FORBIDDEN_ACTION_MAP)},
  returnPrecautions := ${leanStrList(advice.return_precautions)}
}

theorem submitted_case_rule_conformance_verified :
    caseCertificateValid submittedCase expectedAdvice := by
  have hEq : decideCase submittedCase = expectedAdvice := by decide
  rw [← hEq]
  exact decideCase_always_valid_certificate submittedCase

#print axioms submitted_case_rule_conformance_verified
`;
}

function parseAxiomsOutput(stdout) {
  if (stdout.includes("does not depend on any axioms")) return { axioms: [], clean: true };
  const m = stdout.match(/depends on axioms:\s*\[([^\]]*)\]/s);
  if (!m) return { axioms: ["UNKNOWN"], clean: false };
  const axioms = m[1].split(",").map((s) => s.trim()).filter(Boolean);
  return { axioms, clean: axioms.every((ax) => STANDARD_AXIOMS.has(ax)) };
}

export async function evaluateCaseWithLean(rawCase, { certify = false } = {}) {
  const cleanCase = sanitizeClinicalCase(rawCase);
  const t0 = Date.now();
  const { stdout } = await execFileAsync(CLI_BIN, [], {
    cwd: LEAN_DIR,
    env: leanEnv(),
    input: JSON.stringify(cleanCase),
    timeout: 10_000,
  });
  const evalLatencyMs = Date.now() - t0;
  const advice = JSON.parse(stdout.trim());

  const ccLabel = advice.resolved_country_code || "GENERIC_112";
  const response = {
    ...advice,
    probe_questions: advice.required_probes.map((field) => ({ field, question: PROBE_QUESTIONS[field] || field })),
    sbar_prep_questions: advice.sbar_prep_probes.map((field) => ({ field, question: PROBE_QUESTIONS[field] || field })),
    eval_latency_ms: evalLatencyMs,
    rule_conformance_verified: false,
    verification_scope:
      `Rule-conformance evaluation against encoded ${ccLabel} ToxRules protocol ` +
      `(conditional on accurate caller inputs and active local telephone services; not a substitute for clinical judgement).`,
    chatbot_contract: {
      must_not_downgrade_disposition: true,
      allowed_phone_numbers_only: Array.from(
        new Set([advice.medical_emergency_number, ...advice.poison_center_numbers, ...advice.crisis_line_numbers])
      ),
      must_separate_lay_and_clinician_actions: true,
      must_obey_forbidden_actions: advice.forbidden_actions,
      must_include_return_precautions: advice.return_precautions,
    },
  };

  if (certify) {
    const leanSource = generateLeanCertificateSource(cleanCase, advice);
    const dir = await mkdtemp(path.join(tmpdir(), "toxrules-cert-"));
    const caseFile = path.join(dir, "CaseCert.lean");
    const tProof = Date.now();
    try {
      await writeFile(caseFile, leanSource, "utf8");
      const { stdout: leanOut } = await execFileAsync("lake", ["env", "lean", caseFile], {
        cwd: LEAN_DIR,
        env: leanEnv(),
        timeout: 30_000,
      });
      const proofLatencyMs = Date.now() - tProof;
      const { axioms, clean } = parseAxiomsOutput(leanOut);
      if (!clean) throw new Error(`Non-standard axioms detected: ${axioms.join(", ")}`);
      response.rule_conformance_verified = true;
      response.proof_latency_ms = proofLatencyMs;
      response.proof_axioms = axioms;
      response.lean_certificate_source = leanSource;
    } finally {
      await rm(dir, { recursive: true, force: true });
    }
  }

  return response;
}

export async function lookupJurisdictionWithLean(countryCode) {
  const cc = String(countryCode || "").trim().toUpperCase();
  if (!/^[A-Z]{2}$/.test(cc)) throw new Error(`Invalid ISO alpha-2 country_code: ${countryCode}`);
  const { stdout } = await execFileAsync(CLI_BIN, ["lookup", cc], { cwd: LEAN_DIR, env: leanEnv(), timeout: 10_000 });
  return JSON.parse(stdout.trim());
}

export async function listJurisdictionsWithLean() {
  const { stdout } = await execFileAsync(CLI_BIN, ["list-jurisdictions"], { cwd: LEAN_DIR, env: leanEnv(), timeout: 10_000 });
  return JSON.parse(stdout.trim());
}
