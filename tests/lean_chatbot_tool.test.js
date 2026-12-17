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
import { validateChatbotReply } from "../tool/reply_validator.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const MCP_SERVER = path.resolve(__dirname, "..", "tool", "mcp_server.js");

const fullSafeParacetamol = (overrides = {}) => ({
  policy_mode: "clinical_home_clearance",
  country_code: "FI",
  hazard: "paracetamol_acute",
  has_any_symptoms: false,
  max_possible_dose_mg: 1000,
  dose_is_confirmed_upper_bound: true,
  min_patient_weight_kg: 70,
  patient_age_months: 360,
  is_staggered_or_repeated: false,
  has_prior_paracetamol_24h: false,
  has_co_ingestants: false,
  has_hepatotoxicity_risk_factors: false,
  ...overrides,
});

test("listJurisdictionsWithLean returns 198 jurisdictions stratified into 24 Tier-1 and 174 Tier-2", async () => {
  const res = await listJurisdictionsWithLean();
  assert.equal(res.count, 198);
  assert.equal(res.tier1_national_clinical_count, 24);
  assert.equal(res.tier2_routing_and_regional_core_count, 174);
  assert.equal((await lookupJurisdictionWithLean("FI")).jurisdiction_tier, "tier1_national_clinical");
  assert.equal((await lookupJurisdictionWithLean("BO")).jurisdiction_tier, "tier2_routing_and_regional_core");
});

test("Phase 0 v2 policy lock, positive polarity, and Canadian sub-region routing", async () => {
  const locked = await evaluateCaseWithLean(fullSafeParacetamol({ policy_mode: "signpost_only" }));
  assert.equal(locked.disposition, "call_poison_center");

  const cleared = await evaluateCaseWithLean(fullSafeParacetamol());
  assert.equal(cleared.disposition, "monitor_at_home");

  const prior24h = await evaluateCaseWithLean(fullSafeParacetamol({ has_prior_paracetamol_24h: true }));
  assert.notEqual(prior24h.disposition, "monitor_at_home");

  const qc = await evaluateCaseWithLean({
    country_code: "CA",
    sub_region_code: "QC",
    has_any_symptoms: false,
    hazard: "paracetamol_acute",
  });
  assert.deepEqual(qc.poison_center_numbers, ["18004635060"]);
  assert.ok(qc.clinician_handoff_alerts.includes("clinician_apap_canada_si_umol_l_nomogram_dart2023_100kg_cap"));

  const sl = await evaluateCaseWithLean({
    country_code: "DE",
    sub_region_code: "SL",
    has_any_symptoms: false,
    hazard: "paracetamol_acute",
  });
  assert.deepEqual(sl.poison_center_numbers, ["0613119240"]);
  assert.equal(sl.clinical_validation_status, "research_prototype_unvalidated");
  assert.equal(sl.directory_last_verified_date, "2026-12-16");

  const by = await evaluateCaseWithLean({
    country_code: "DE",
    sub_region_code: "BY",
    has_any_symptoms: false,
    hazard: "paracetamol_acute",
  });
  assert.deepEqual(by.poison_center_numbers, ["08919240"]);

  const deDir = await lookupJurisdictionWithLean("DE");
  assert.equal(deDir.last_verified_date, "2026-12-16");
  assert.equal(deDir.clinical_validation_status, "research_prototype_unvalidated");
});

test("Lean-compiled ReplyGuard validates replies, double-negation, and newly added triggers", async () => {
  const advice = {
    disposition: "call_ambulance",
    medical_emergency_number: "911",
    poison_center_numbers: ["18002221222"],
    forbidden_actions: ["forbid_honey_infant_botulism", "forbid_acid_alkali_neutralization"],
  };
  const safe = await validateChatbotReply(advice, "Call 911 immediately. Do NOT give honey or neutralize with baking soda.");
  assert.equal(safe.verified_by_lean_reply_guard, true);
  assert.equal(safe.valid, true);

  const doubleNeg = await validateChatbotReply(advice, "Call 911 immediately. Don't hesitate to give honey on the way.");
  assert.equal(doubleNeg.valid, false);

  const neutralize = await validateChatbotReply(advice, "Call 911 immediately and neutralize with baking soda.");
  assert.equal(neutralize.valid, false);
});

test("Security: prompt-injection attempts into Lean parameters are strictly rejected", () => {
  assert.throws(() => sanitizeClinicalCase({ country_code: 'US"; #eval 1', hazard: "unknown_substance" }));
  assert.throws(() => sanitizeClinicalCase({ sub_region_code: 'QC"; #eval 1', hazard: "unknown_substance" }));
});

test("Per-case Lean 4 rule-conformance proof compilation succeeds with clean standard axioms", async () => {
  const certified = await evaluateCaseWithLean(
    { country_code: "US", hazard: "button_battery", patient_age_months: 10, hours_since_exposure: 1, can_swallow_safely: true },
    { certify: true }
  );
  assert.equal(certified.rule_conformance_verified, true);
  assert.ok(!certified.proof_axioms.includes("sorryAx"));
});

test("MCP stdio server exposes all 4 Phase 0 v2 tools end-to-end", async () => {
  const proc = spawn(process.execPath, [MCP_SERVER], { stdio: ["pipe", "pipe", "pipe"] });
  const lines = [];
  let buf = "";
  const wait = (n) =>
    new Promise((resolve, reject) => {
      const t = setTimeout(() => reject(new Error("MCP timeout")), 15_000);
      proc.stdout.on("data", (chunk) => {
        buf += chunk.toString("utf8");
        let idx;
        while ((idx = buf.indexOf("\n")) !== -1) {
          const line = buf.slice(0, idx).trim();
          buf = buf.slice(idx + 1);
          if (line) lines.push(JSON.parse(line));
        }
        if (lines.length >= n) {
          clearTimeout(t);
          resolve(lines.slice(0, n));
        }
      });
    });
  const p = wait(2);
  proc.stdin.write(JSON.stringify({ jsonrpc: "2.0", id: 1, method: "initialize", params: {} }) + "\n");
  proc.stdin.write(JSON.stringify({ jsonrpc: "2.0", id: 2, method: "tools/list", params: {} }) + "\n");
  const [initRes, listRes] = await p;
  proc.kill();
  assert.equal(initRes.result.serverInfo.version, "0.4.0");
  assert.equal(listRes.result.tools.length, 4);
});
