#!/usr/bin/env node
/**
 * Zero-dependency Model Context Protocol (MCP) JSON-RPC 2.0 stdio server (Phase 0 v2).
 * Exact Node.js mirror of `tool/mcp_server.py`, delegating BOTH evaluation and post-response
 * validation directly to the compiled Lean 4 `toxrules-cli` binary.
 */

import readline from "node:readline";
import {
  HAZARD_MAP,
  POLICY_MODE_MAP,
  RED_FLAG_MAP,
  evaluateCaseWithLean,
  lookupJurisdictionWithLean,
} from "./lean_verifier.js";
import { validateChatbotReply } from "./reply_validator.js";

const CASE_INPUT_SCHEMA = {
  type: "object",
  properties: {
    policy_mode: { type: "string", enum: Object.keys(POLICY_MODE_MAP), default: "signpost_only" },
    country_code: { type: ["string", "null"] },
    sub_region_code: { type: ["string", "null"] },
    active_red_flags: { type: "array", items: { type: "string", enum: Object.keys(RED_FLAG_MAP) } },
    intentional_self_harm: { type: "boolean" },
    has_any_symptoms: { type: ["boolean", "null"] },
    hazard: { type: "string", enum: Object.keys(HAZARD_MAP) },
    max_possible_dose_mg: { type: ["integer", "null"], minimum: 0 },
    dose_is_confirmed_upper_bound: { type: ["boolean", "null"] },
    min_patient_weight_kg: { type: ["integer", "null"], minimum: 1 },
    patient_age_months: { type: ["integer", "null"], minimum: 0 },
    hours_since_exposure: { type: ["integer", "null"], minimum: 0 },
    is_staggered_or_repeated: { type: ["boolean", "null"] },
    has_prior_paracetamol_24h: { type: ["boolean", "null"] },
    has_co_ingestants: { type: ["boolean", "null"] },
    has_hepatotoxicity_risk_factors: { type: ["boolean", "null"] },
    has_choking_or_airway_hazard: { type: ["boolean", "null"] },
    can_swallow_safely: { type: ["boolean", "null"] },
    spo2_percent: { type: ["integer", "null"], minimum: 0, maximum: 100 },
    local_minute_of_day: { type: ["integer", "null"], minimum: 0, maximum: 1439 },
    is_australian_or_png_elapid: { type: ["boolean", "null"] },
    is_box_jellyfish: { type: "boolean" },
    qrs_widened: { type: "boolean" },
    certify_with_lean_kernel: { type: "boolean" },
  },
  required: ["hazard"],
};

const TOOLS = [
  {
    name: "tox_evaluate_case",
    description:
      "Evaluate & probe a poisoning case via the compiled Lean 4 DecisionEngine (198 jurisdictions, default policy_mode='signpost_only'). Uses positive-polarity flags, type-safe lay vs clinician actions, sub-region routing (Canada QC/NU), and country-specific SBAR alerts.",
    inputSchema: CASE_INPUT_SCHEMA,
  },
  {
    name: "tox_compile_case_proof",
    description:
      "Synthesize a per-case Lean 4 rule-conformance theorem, compile it live against the precompiled ToxRules .olean database, and audit #print axioms.",
    inputSchema: CASE_INPUT_SCHEMA,
  },
  {
    name: "tox_validate_chatbot_reply",
    description:
      "Validate a drafted chatbot reply via the compiled Lean 4 ReplyGuard engine: checks verified phone allowlist, clause-bounded negation + double-negation ('don't hesitate to give...'), disposition floor lock, and lay-vs-clinician ICU boundary.",
    inputSchema: {
      type: "object",
      properties: {
        certified_advice: { type: "object" },
        draft_reply: { type: "string" },
        audience: { type: "string", enum: ["lay", "clinician"], default: "lay" },
      },
      required: ["certified_advice", "draft_reply"],
    },
  },
  {
    name: "tox_lookup_jurisdiction",
    description: "Look up verified emergency, poison-center, crisis numbers, and Tier-1/Tier-2 status for any of 198 jurisdictions.",
    inputSchema: {
      type: "object",
      properties: { country_code: { type: "string" } },
      required: ["country_code"],
    },
  },
];

function send(msg) {
  process.stdout.write(`${JSON.stringify(msg)}\n`);
}

async function handleRequest(req) {
  const { id, method, params } = req;
  if (method === "initialize") {
    return send({
      jsonrpc: "2.0",
      id,
      result: {
        protocolVersion: "2024-11-05",
        capabilities: { tools: {} },
        serverInfo: { name: "toxrules-lean4-mcp", version: "0.4.0" },
      },
    });
  }
  if (method === "notifications/initialized") return;
  if (method === "tools/list") return send({ jsonrpc: "2.0", id, result: { tools: TOOLS } });
  if (method === "tools/call") {
    const toolName = params?.name;
    const args = params?.arguments || {};
    try {
      let result;
      if (toolName === "tox_evaluate_case") {
        result = await evaluateCaseWithLean(args, { certify: Boolean(args.certify_with_lean_kernel) });
      } else if (toolName === "tox_compile_case_proof") {
        result = await evaluateCaseWithLean(args, { certify: true });
      } else if (toolName === "tox_validate_chatbot_reply") {
        result = await validateChatbotReply(args.certified_advice || {}, args.draft_reply || "", args.audience || "lay");
      } else if (toolName === "tox_lookup_jurisdiction") {
        result = await lookupJurisdictionWithLean(args.country_code);
      } else {
        throw new Error(`Unknown tool: ${toolName}`);
      }
      return send({
        jsonrpc: "2.0",
        id,
        result: {
          content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
          structuredContent: result,
        },
      });
    } catch (err) {
      return send({
        jsonrpc: "2.0",
        id,
        result: { isError: true, content: [{ type: "text", text: `Error: ${err.message}` }] },
      });
    }
  }
  if (id !== undefined) {
    send({ jsonrpc: "2.0", id, error: { code: -32601, message: `Method not found: ${method}` } });
  }
}

const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on("line", (line) => {
  const trimmed = line.trim();
  if (!trimmed) return;
  try {
    handleRequest(JSON.parse(trimmed));
  } catch (err) {
    send({ jsonrpc: "2.0", id: null, error: { code: -32700, message: `Parse error: ${err.message}` } });
  }
});
