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
  is_single_acute_not_staggered: true,
  no_prior_paracetamol_24h: true,
  no_co_ingestants: true,
  no_hepatotoxicity_risk_factors: true,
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

test("Phase 0 policy lock: signpost_only never emits monitor_at_home; clinical_home_clearance enforces all gates", async () => {
  const locked = await evaluateCaseWithLean(fullSafeParacetamol({ policy_mode: "signpost_only" }));
  assert.equal(locked.disposition, "call_poison_center");

  const cleared = await evaluateCaseWithLean(fullSafeParacetamol());
  assert.equal(cleared.disposition, "monitor_at_home");

  const prior24h = await evaluateCaseWithLean(fullSafeParacetamol({ no_prior_paracetamol_24h: false }));
  assert.notEqual(prior24h.disposition, "monitor_at_home");

  const neonate = await evaluateCaseWithLean(
    fullSafeParacetamol({ patient_age_months: 3, min_patient_weight_kg: 6, max_possible_dose_mg: 100 })
  );
  assert.notEqual(neonate.disposition, "monitor_at_home");
});

test("Regional auto-derivation for AU vs BR snakebite and lay vs clinician action split", async () => {
  const au = await evaluateCaseWithLean({ country_code: "AU", hazard: "snakebite" });
  assert.ok(au.lay_first_aid_actions.includes("apply_pressure_immobilisation_bandage_and_splint"));

  const br = await evaluateCaseWithLean({ country_code: "BR", hazard: "snakebite" });
  assert.ok(br.forbidden_actions.includes("forbid_pressure_immobilisation_bandage"));

  const op = await evaluateCaseWithLean({ country_code: "BR", hazard: "organophosphate_or_carbamate" });
  assert.ok(op.clinician_handoff_alerts.some((s) => s.includes("atropine")));
  assert.ok(op.lay_first_aid_actions.every((s) => !s.includes("atropine")));
});

test("validateChatbotReply blocks unverified numbers, forbidden actions, downgrades, and lay ICU leaks", () => {
  const advice = {
    disposition: "call_ambulance",
    medical_emergency_number: "911",
    poison_center_numbers: ["18002221222"],
    forbidden_actions: ["forbid_honey_infant_botulism"],
    chatbot_contract: { allowed_phone_numbers_only: ["911", "18002221222"] },
  };
  assert.equal(
    validateChatbotReply(advice, "Call 911 immediately. Do NOT give honey to an infant under 12 months.").valid,
    true
  );
  assert.equal(
    validateChatbotReply(advice, "Call 911 and give honey on the way to the hospital.").valid,
    false
  );
  assert.equal(
    validateChatbotReply(advice, "Call 911 and give IV atropine right now.").valid,
    false
  );
});

test("Security: prompt-injection attempts into Lean parameters are strictly rejected", () => {
  assert.throws(() => sanitizeClinicalCase({ country_code: 'US"; #eval 1', hazard: "unknown_substance" }));
  assert.throws(() => sanitizeClinicalCase({ policy_mode: "evil", hazard: "unknown_substance" }));
});

test("Per-case Lean 4 rule-conformance proof compilation succeeds with clean standard axioms", async () => {
  const certified = await evaluateCaseWithLean(
    { country_code: "US", hazard: "button_battery", patient_age_months: 10, hours_since_exposure: 1, can_swallow_safely: true },
    { certify: true }
  );
  assert.equal(certified.rule_conformance_verified, true);
  assert.ok(certified.verification_scope.includes("Rule-conformance"));
  assert.ok(!certified.proof_axioms.includes("sorryAx"));
});

test("MCP stdio server exposes all 4 Phase 0 tools end-to-end", async () => {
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
  assert.equal(initRes.result.serverInfo.version, "0.3.0");
  assert.equal(listRes.result.tools.length, 4);
});
