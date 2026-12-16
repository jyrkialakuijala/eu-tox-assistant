import { execFile } from "node:child_process";
import { mkdtemp, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..");
const LEAN_DIR = path.join(REPO_ROOT, "lean");
const CLI_BIN = path.join(LEAN_DIR, ".lake", "build", "bin", "toxrules-cli");

/** Closed-domain enums matching `lean/ToxRules/DecisionEngine.lean` (100% injection-safe). */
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
  red_flag_status: ".redFlagStatus",
  current_symptoms: ".currentSymptoms",
  substance_identity: ".substanceIdentity",
  max_possible_dose_mg: ".maxPossibleDoseMg",
  min_patient_weight_kg: ".minPatientWeightKg",
  time_since_exposure: ".timeSinceExposure",
  battery_child_age_months: ".batteryChildAgeMonths",
  snake_or_bite_location: ".snakeOrBiteLocation",
});

export const PROBE_QUESTIONS = Object.freeze({
  country_code: "Which country (and state/province, if in Canada/Germany) is the person currently in so I can provide verified local emergency and poison-control numbers?",
  red_flag_status: "Is the person fully awake and breathing normally, with no seizures, airway/lip swelling, severe vomiting/bleeding, or confusion?",
  current_symptoms: "Does the person have ANY symptoms right now (nausea, pain, drowsiness, mouth/skin burns, cough, or anything unusual)?",
  substance_identity: "What is the exact product name, active ingredient, and strength (including whether it is immediate-release or modified/extended-release)?",
  max_possible_dose_mg: "What is the MAXIMUM possible amount (worst-case number of tablets/mL/mg) the person could have swallowed or been exposed to?",
  min_patient_weight_kg: "What is the person's approximate weight in kg (or age, so we can bound weight conservatively)?",
  time_since_exposure: "Roughly how many minutes or hours ago did the exposure happen?",
  battery_child_age_months: "How old is the child in months? (Critical: honey is strictly forbidden under 12 months due to infant botulism.)",
  snake_or_bite_location: "What species or appearance was the snake/spider/marine animal, and in which country/region did the bite or sting occur?",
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
  if (!Number.isInteger(n) || n < 0 || n > 1_000_000_000) {
    throw new Error(`Expected non-negative integer, got: ${val}`);
  }
  return n;
}

function optBool(val) {
  if (val === null || val === undefined) return null;
  if (typeof val !== "boolean") throw new Error(`Expected boolean, got: ${val}`);
  return val;
}

/** Strictly sanitize and validate a chatbot-submitted clinical case (immune to Lean injection). */
export function sanitizeClinicalCase(raw = {}) {
  let country_code = null;
  if (raw.country_code !== null && raw.country_code !== undefined && raw.country_code !== "") {
    const cc = String(raw.country_code).trim().toUpperCase();
    if (!/^[A-Z]{2}$/.test(cc)) {
      throw new Error(`Invalid ISO alpha-2 country_code: ${raw.country_code}`);
    }
    country_code = cc;
  }

  const active_red_flags = [];
  if (Array.isArray(raw.active_red_flags)) {
    for (const rf of raw.active_red_flags) {
      const key = String(rf).trim();
      if (!(key in RED_FLAG_MAP)) {
        throw new Error(`Unknown red flag id: ${rf}`);
      }
      if (!active_red_flags.includes(key)) active_red_flags.push(key);
    }
  }

  const hazard = raw.hazard ? String(raw.hazard).trim() : "unknown_substance";
  if (!(hazard in HAZARD_MAP)) {
    throw new Error(`Unknown hazard class: ${hazard}`);
  }

  const local_minute_of_day = optNat(raw.local_minute_of_day);
  if (local_minute_of_day !== null && local_minute_of_day >= 1440) {
    throw new Error(`local_minute_of_day must be in 0..1439, got: ${local_minute_of_day}`);
  }

  return {
    country_code,
    active_red_flags,
    intentional_self_harm: Boolean(raw.intentional_self_harm),
    has_any_symptoms: optBool(raw.has_any_symptoms),
    hazard,
    max_possible_dose_mg: optNat(raw.max_possible_dose_mg),
    min_patient_weight_kg: optNat(raw.min_patient_weight_kg),
    patient_age_months: optNat(raw.patient_age_months),
    hours_since_exposure: optNat(raw.hours_since_exposure),
    can_swallow_safely: optBool(raw.can_swallow_safely),
    spo2_percent: optNat(raw.spo2_percent),
    local_minute_of_day,
    is_australian_or_png_elapid: Boolean(raw.is_australian_or_png_elapid),
    is_box_jellyfish: Boolean(raw.is_box_jellyfish),
    qrs_widened: Boolean(raw.qrs_widened),
  };
}

function leanStr(s) {
  return JSON.stringify(String(s));
}

function leanOptStr(s) {
  return s === null ? "none" : `(some ${leanStr(s)})`;
}

function leanOptNat(n) {
  return n === null ? "none" : `(some ${n})`;
}

function leanOptBool(b) {
  return b === null ? "none" : `(some ${b ? "true" : "false"})`;
}

function leanStrList(arr) {
  return `[${arr.map(leanStr).join(", ")}]`;
}

/** Synthesize a self-contained Lean 4 theorem module compiled against `ToxRules.DecisionEngine`. */
export function generateLeanCertificateSource(cleanCase, advice) {
  const rfList = `[${cleanCase.active_red_flags.map((k) => RED_FLAG_MAP[k]).join(", ")}]`;
  const probeList = `[${advice.required_probes.map((k) => PROBE_FIELD_MAP[k]).join(", ")}]`;

  return `import ToxRules.DecisionEngine

open ToxRules ToxRules.Routing ToxRules.Triage ToxRules.DecisionEngine

def submittedCase : ClinicalCase := {
  countryCode := ${leanOptStr(cleanCase.country_code)},
  activeRedFlags := ${rfList},
  intentionalSelfHarm := ${cleanCase.intentional_self_harm ? "true" : "false"},
  hasAnySymptoms := ${leanOptBool(cleanCase.has_any_symptoms)},
  hazard := ${HAZARD_MAP[cleanCase.hazard]},
  maxPossibleDoseMg := ${leanOptNat(cleanCase.max_possible_dose_mg)},
  minPatientWeightKg := ${leanOptNat(cleanCase.min_patient_weight_kg)},
  patientAgeMonths := ${leanOptNat(cleanCase.patient_age_months)},
  hoursSinceExposure := ${leanOptNat(cleanCase.hours_since_exposure)},
  canSwallowSafely := ${leanOptBool(cleanCase.can_swallow_safely)},
  spo2Percent := ${leanOptNat(cleanCase.spo2_percent)},
  localMinuteOfDay := ${leanOptNat(cleanCase.local_minute_of_day)},
  isAustralianOrPngElapid := ${cleanCase.is_australian_or_png_elapid ? "true" : "false"},
  isBoxJellyfish := ${cleanCase.is_box_jellyfish ? "true" : "false"},
  qrsWidened := ${cleanCase.qrs_widened ? "true" : "false"}
}

def expectedAdvice : CertifiedAdvice := {
  disposition := ${DISPOSITION_MAP[advice.disposition]},
  resolvedCountryCode := ${leanOptStr(advice.resolved_country_code)},
  medicalEmergencyNumber := ${leanStr(advice.medical_emergency_number)},
  poisonCenterNumbers := ${leanStrList(advice.poison_center_numbers)},
  crisisLineNumbers := ${leanStrList(advice.crisis_line_numbers)},
  requiredProbes := ${probeList},
  mandatoryActions := ${leanStrList(advice.mandatory_actions)},
  forbiddenActions := ${leanStrList(advice.forbidden_actions)},
  returnPrecautions := ${leanStrList(advice.return_precautions)}
}

theorem submitted_case_kernel_certified :
    caseCertificateValid submittedCase expectedAdvice := by
  have hEq : decideCase submittedCase = expectedAdvice := by decide
  rw [← hEq]
  exact decideCase_always_valid_certificate submittedCase

#print axioms submitted_case_kernel_certified
`;
}

function parseAxiomsOutput(stdout) {
  if (stdout.includes("does not depend on any axioms")) {
    return { axioms: [], clean: true };
  }
  const m = stdout.match(/depends on axioms:\s*\[([^\]]*)\]/s);
  if (!m) return { axioms: ["UNKNOWN"], clean: false };
  const axioms = m[1].split(",").map((s) => s.trim()).filter(Boolean);
  const clean = axioms.every((ax) => STANDARD_AXIOMS.has(ax));
  return { axioms, clean };
}

/**
 * Evaluate a clinical case with the compiled Lean 4 `ToxRules.DecisionEngine` binary, and
 * optionally compile a fresh per-case Lean 4 proof certificate directly against the precompiled
 * `ToxRules` `.olean` database!
 */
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

  const probe_questions = advice.required_probes.map((field) => ({
    field,
    question: PROBE_QUESTIONS[field] || field,
  }));

  const response = {
    ...advice,
    probe_questions,
    eval_latency_ms: evalLatencyMs,
    kernel_certified: false,
    chatbot_contract: {
      must_not_downgrade_disposition: true,
      allowed_phone_numbers_only: Array.from(
        new Set([
          advice.medical_emergency_number,
          ...advice.poison_center_numbers,
          ...advice.crisis_line_numbers,
        ])
      ),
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
      if (!clean) {
        throw new Error(`Non-standard axioms detected in Lean certificate: ${axioms.join(", ")}`);
      }
      response.kernel_certified = true;
      response.proof_latency_ms = proofLatencyMs;
      response.proof_axioms = axioms;
      response.lean_certificate_source = leanSource;
    } finally {
      await rm(dir, { recursive: true, force: true });
    }
  }

  return response;
}

/** Query any of the 198 verified jurisdictions directly from the compiled Lean 4 binary. */
export async function lookupJurisdictionWithLean(countryCode) {
  const cc = String(countryCode || "").trim().toUpperCase();
  if (!/^[A-Z]{2}$/.test(cc)) {
    throw new Error(`Invalid ISO alpha-2 country_code: ${countryCode}`);
  }
  const { stdout } = await execFileAsync(CLI_BIN, ["lookup", cc], {
    cwd: LEAN_DIR,
    env: leanEnv(),
    timeout: 10_000,
  });
  return JSON.parse(stdout.trim());
}

/** List all 198 verified ISO alpha-2 codes directly from the compiled Lean 4 binary. */
export async function listJurisdictionsWithLean() {
  const { stdout } = await execFileAsync(CLI_BIN, ["list-jurisdictions"], {
    cwd: LEAN_DIR,
    env: leanEnv(),
    timeout: 10_000,
  });
  return JSON.parse(stdout.trim());
}
