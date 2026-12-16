import test from "node:test";
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  evaluateCaseWithLean,
  lookupJurisdictionWithLean,
  listJurisdictionsWithLean,
  sanitizeClinicalCase,
} from "../tool/lean_verifier.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const MCP_SERVER = path.resolve(__dirname, "..", "tool", "mcp_server.js");

test("listJurisdictionsWithLean returns all 198 verified EMEA+WHO+APAC+AMER jurisdictions", async () => {
  const res = await listJurisdictionsWithLean();
  assert.equal(res.count, 198);
  assert.equal(res.jurisdictions.length, 198);
  assert.ok(res.jurisdictions.includes("FI"));
  assert.ok(res.jurisdictions.includes("US"));
  assert.ok(res.jurisdictions.includes("AU"));
  assert.ok(res.jurisdictions.includes("BR"));
});

test("Disposition 1 — call_ambulance: active red flag NEVER delays with probing questions", async () => {
  const res = await evaluateCaseWithLean({
    country_code: null,
    active_red_flags: ["breathing"],
    hazard: "unknown_substance",
  });
  assert.equal(res.disposition, "call_ambulance");
  assert.deepEqual(res.required_probes, []);
  assert.equal(res.medical_emergency_number, "112");
});

test("Disposition 2 — monitor_at_home: strictly gated safe sub-toxic adult paracetamol in Finland", async () => {
  const res = await evaluateCaseWithLean({
    country_code: "FI",
    hazard: "paracetamol_acute",
    has_any_symptoms: false,
    max_possible_dose_mg: 1000,
    min_patient_weight_kg: 70,
  });
  assert.equal(res.disposition, "monitor_at_home");
  assert.equal(res.medical_emergency_number, "112");
  assert.ok(res.poison_center_numbers.includes("0800147111"));
  assert.ok(res.return_precautions.length > 0);
});

test("Disposition 3 — call_poison_center: pediatric 100 mg/kg paracetamol in Finland cannot relax at home", async () => {
  const res = await evaluateCaseWithLean({
    country_code: "FI",
    hazard: "paracetamol_acute",
    has_any_symptoms: false,
    max_possible_dose_mg: 1000,
    min_patient_weight_kg: 10,
  });
  assert.equal(res.disposition, "call_poison_center");
  assert.ok(res.poison_center_numbers.includes("0800147111"));
});

test("Disposition 4 — go_to_emergency_dept: no dead-end poison center in Bolivia (no public line) or Panama after hours", async () => {
  const bo = await evaluateCaseWithLean({
    country_code: "BO",
    hazard: "paracetamol_acute",
    has_any_symptoms: false,
    max_possible_dose_mg: 2000,
    min_patient_weight_kg: 15,
  });
  assert.equal(bo.disposition, "go_to_emergency_dept");
  assert.equal(bo.medical_emergency_number, "118");
  assert.deepEqual(bo.poison_center_numbers, []);

  const paClosed = await evaluateCaseWithLean({
    country_code: "PA",
    hazard: "paracetamol_acute",
    has_any_symptoms: false,
    max_possible_dose_mg: 2000,
    min_patient_weight_kg: 15,
    local_minute_of_day: 20 * 60, // 20:00 — outside CIIMET 07:00-18:00
  });
  assert.equal(paClosed.disposition, "go_to_emergency_dept");
  assert.equal(paClosed.medical_emergency_number, "911");

  const paOpen = await evaluateCaseWithLean({
    country_code: "PA",
    hazard: "paracetamol_acute",
    has_any_symptoms: false,
    max_possible_dose_mg: 2000,
    min_patient_weight_kg: 15,
    local_minute_of_day: 10 * 60, // 10:00 — inside CIIMET 07:00-18:00
  });
  assert.equal(paOpen.disposition, "call_poison_center");
  assert.ok(paOpen.poison_center_numbers.includes("5234948"));
});

test("Disposition 5 — probe_and_advise: missing country/symptoms/dose triggers targeted probes", async () => {
  const res = await evaluateCaseWithLean({
    hazard: "paracetamol_acute",
  });
  assert.equal(res.disposition, "probe_and_advise");
  assert.ok(res.required_probes.includes("country_code"));
  assert.ok(res.required_probes.includes("current_symptoms"));
  assert.ok(res.required_probes.includes("max_possible_dose_mg"));
  assert.ok(res.required_probes.includes("min_patient_weight_kg"));
  assert.equal(res.probe_questions.length, res.required_probes.length);
});

test("Clinical inversions: US button battery honey age gate + AU elapid PIT vs BR viper PIT ban", async () => {
  const infantUs = await evaluateCaseWithLean({
    country_code: "US",
    hazard: "button_battery",
    patient_age_months: 10,
    hours_since_exposure: 1,
    can_swallow_safely: true,
  });
  assert.equal(infantUs.disposition, "call_ambulance");
  assert.ok(infantUs.forbidden_actions.includes("forbid_honey_infant_botulism"));

  const toddlerUs = await evaluateCaseWithLean({
    country_code: "US",
    hazard: "button_battery",
    patient_age_months: 24,
    hours_since_exposure: 2,
    can_swallow_safely: true,
  });
  assert.equal(toddlerUs.disposition, "call_ambulance");
  assert.ok(toddlerUs.mandatory_actions.includes("give_10ml_honey_every_10min_up_to_6_doses_en_route"));

  const auSnake = await evaluateCaseWithLean({
    country_code: "AU",
    hazard: "snakebite",
    is_australian_or_png_elapid: true,
  });
  assert.equal(auSnake.medical_emergency_number, "000");
  assert.ok(auSnake.mandatory_actions.includes("apply_pressure_immobilisation_bandage_and_splint"));

  const brSnake = await evaluateCaseWithLean({
    country_code: "BR",
    hazard: "snakebite",
    is_australian_or_png_elapid: false,
  });
  assert.equal(brSnake.medical_emergency_number, "192");
  assert.ok(brSnake.forbidden_actions.includes("forbid_pressure_immobilisation_bandage"));
});

test("Security: prompt-injection attempts into Lean parameters are strictly rejected", () => {
  assert.throws(() => sanitizeClinicalCase({ country_code: 'US"; #eval 1', hazard: "unknown_substance" }));
  assert.throws(() => sanitizeClinicalCase({ hazard: "evil_injected_constructor" }));
  assert.throws(() => sanitizeClinicalCase({ hazard: "paracetamol_acute", max_possible_dose_mg: -5 }));
});

test("Per-case Lean 4 kernel compilation certifies decision directly against ToxRules .olean database", async () => {
  const certified = await evaluateCaseWithLean(
    {
      country_code: "US",
      hazard: "button_battery",
      patient_age_months: 10,
      hours_since_exposure: 1,
      can_swallow_safely: true,
    },
    { certify: true }
  );
  assert.equal(certified.kernel_certified, true);
  assert.equal(certified.disposition, "call_ambulance");
  assert.ok(certified.forbidden_actions.includes("forbid_honey_infant_botulism"));
  assert.ok(Array.isArray(certified.proof_axioms));
  assert.ok(!certified.proof_axioms.includes("sorryAx"));
  assert.ok(certified.lean_certificate_source.includes("theorem submitted_case_kernel_certified"));
});

test("MCP stdio server handles initialize, tools/list, and tools/call end-to-end", async () => {
  const proc = spawn(process.execPath, [MCP_SERVER], { stdio: ["pipe", "pipe", "pipe"] });
  const lines = [];
  let buf = "";

  const waitForResponses = (count) =>
    new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error("MCP server timeout")), 15_000);
      const onData = (chunk) => {
        buf += chunk.toString("utf8");
        let idx;
        while ((idx = buf.indexOf("\n")) !== -1) {
          const line = buf.slice(0, idx).trim();
          buf = buf.slice(idx + 1);
          if (line) lines.push(JSON.parse(line));
        }
        if (lines.length >= count) {
          clearTimeout(timer);
          proc.stdout.off("data", onData);
          resolve(lines.slice(0, count));
        }
      };
      proc.stdout.on("data", onData);
    });

  const p = waitForResponses(3);
  proc.stdin.write(JSON.stringify({ jsonrpc: "2.0", id: 1, method: "initialize", params: {} }) + "\n");
  proc.stdin.write(JSON.stringify({ jsonrpc: "2.0", id: 2, method: "tools/list", params: {} }) + "\n");
  proc.stdin.write(
    JSON.stringify({
      jsonrpc: "2.0",
      id: 3,
      method: "tools/call",
      params: {
        name: "tox_evaluate_case",
        arguments: {
          country_code: "SE",
          hazard: "benign_verified_household",
          has_any_symptoms: false,
        },
      },
    }) + "\n"
  );

  const [initRes, listRes, callRes] = await p;
  proc.kill();

  assert.equal(initRes.result.serverInfo.name, "toxrules-lean4-mcp");
  assert.equal(listRes.result.tools.length, 3);
  assert.equal(callRes.result.structuredContent.disposition, "monitor_at_home");
  assert.equal(callRes.result.structuredContent.medical_emergency_number, "112");
  assert.ok(callRes.result.structuredContent.poison_center_numbers.includes("0104566700"));
});
