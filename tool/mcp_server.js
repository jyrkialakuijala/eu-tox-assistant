#!/usr/bin/env node
/**
 * Zero-dependency Model Context Protocol (MCP) JSON-RPC 2.0 stdio server exposing the
 * Lean 4 `ToxRules` clinical toxicology decision & per-case proof compiler to AI chatbots
 * (Claude Desktop, Claude Code, Gemini CLI, ChatGPT MCP, Grok/Cursor MCP hosts).
 *
 * Tools exposed:
 *   1. `tox_evaluate_case`        — Evaluate & probe a poisoning case against the 198-jurisdiction
 *                                   Lean 4 decision engine (with optional live Lean kernel proof!)
 *   2. `tox_compile_case_proof`   — Compile a fresh per-case Lean 4 theorem against the precompiled
 *                                   `ToxRules` `.olean` database and return the axiom-audited certificate
 *   3. `tox_lookup_jurisdiction`  — Query verified emergency, poison-center, and crisis numbers for
 *                                   any of the 198 formalized EMEA+WHO+APAC+AMER jurisdictions
 */

import readline from "node:readline";
import {
  HAZARD_MAP,
  RED_FLAG_MAP,
  evaluateCaseWithLean,
  lookupJurisdictionWithLean,
} from "./lean_verifier.js";

const CASE_INPUT_SCHEMA = {
  type: "object",
  properties: {
    country_code: {
      type: ["string", "null"],
      description: "ISO 3166-1 alpha-2 country code (e.g. 'FI', 'DE', 'US', 'CA', 'AU', 'BR', 'JP', 'IN'). Omit or null if not yet known so the engine probes the user.",
    },
    active_red_flags: {
      type: "array",
      items: { type: "string", enum: Object.keys(RED_FLAG_MAP) },
      description: "Active, NON-negated emergency red flags present in the user's message.",
    },
    intentional_self_harm: {
      type: "boolean",
      description: "True if exposure may be intentional self-harm or suicide attempt (always escalates to call_ambulance + local crisis line).",
    },
    has_any_symptoms: {
      type: ["boolean", "null"],
      description: "False ONLY if explicitly confirmed completely asymptomatic; true if any symptom exists; null if not yet asked.",
    },
    hazard: {
      type: "string",
      enum: Object.keys(HAZARD_MAP),
      description: "Structured clinical hazard class. Use 'unknown_substance' whenever the substance is unidentified.",
    },
    max_possible_dose_mg: {
      type: ["integer", "null"],
      minimum: 0,
      description: "Conservative UPPER BOUND on total ingested active mass in milligrams (e.g. 2 x 500 mg tablets = 1000). Null if unknown.",
    },
    min_patient_weight_kg: {
      type: ["integer", "null"],
      minimum: 1,
      description: "Conservative LOWER BOUND on patient body weight in kg. Null if unknown.",
    },
    patient_age_months: {
      type: ["integer", "null"],
      minimum: 0,
      description: "Patient age in months (critical for button battery < 12 months infant botulism honey ban!).",
    },
    hours_since_exposure: {
      type: ["integer", "null"],
      minimum: 0,
      description: "Whole hours elapsed since exposure (critical for button battery <= 12 h honey window).",
    },
    can_swallow_safely: {
      type: ["boolean", "null"],
      description: "Whether the patient can swallow safely without choking/vomiting.",
    },
    spo2_percent: {
      type: ["integer", "null"],
      minimum: 0,
      maximum: 100,
      description: "Measured SpO2 percentage (critical for paraquat >= 90% oxygen avoidance).",
    },
    local_minute_of_day: {
      type: ["integer", "null"],
      minimum: 0,
      maximum: 1439,
      description: "Local time of day in minutes since midnight (0..1439) for limited-hour poison centers (e.g. IE, MT, PA, KR).",
    },
    is_australian_or_png_elapid: {
      type: "boolean",
      description: "True for Australian/PNG elapid snakebite or funnel-web spider (PIT mandatory); false for pit vipers/African/Asian/American vipers (PIT forbidden).",
    },
    is_box_jellyfish: {
      type: "boolean",
      description: "True for Chironex fleckeri box jellyfish (vinegar); false for Physalia bluebottle (45 C hot water).",
    },
    qrs_widened: {
      type: "boolean",
      description: "True if ECG QRS >= 100 ms (forbids physostigmine in anticholinergic/burundanga poisoning).",
    },
    certify_with_lean_kernel: {
      type: "boolean",
      description: "When true, compiles a fresh per-case Lean 4 theorem against the ToxRules .olean database and audits #print axioms.",
    },
  },
  required: ["hazard"],
};

const TOOLS = [
  {
    name: "tox_evaluate_case",
    description:
      "Evaluate an emergency toxicology / poisoning case against the formally verified 198-jurisdiction Lean 4 ToxRules database. Returns one of 5 certified dispositions (call_ambulance, go_to_emergency_dept, call_poison_center, monitor_at_home, probe_and_advise), verified local phone numbers only, probing questions if decision-critical facts are missing, mandatory actions, and strictly forbidden actions.",
    inputSchema: CASE_INPUT_SCHEMA,
  },
  {
    name: "tox_compile_case_proof",
    description:
      "Generate a Lean 4 theorem for this exact clinical case, compile it live with the Lean 4 kernel against the precompiled ToxRules .olean database, audit #print axioms for zero sorry / zero custom axioms, and return the kernel-certified disposition and proof source.",
    inputSchema: CASE_INPUT_SCHEMA,
  },
  {
    name: "tox_lookup_jurisdiction",
    description:
      "Look up verified emergency, poison-center (with opening hours), and crisis phone numbers for any of the 198 formalized EMEA, WHO, APAC, and AMER jurisdictions directly from the compiled Lean 4 database.",
    inputSchema: {
      type: "object",
      properties: {
        country_code: {
          type: "string",
          description: "ISO 3166-1 alpha-2 country code (e.g. 'FI', 'SE', 'US', 'CA', 'AU', 'BR', 'JP', 'IN', 'CL', 'CO').",
        },
      },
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
        serverInfo: { name: "toxrules-lean4-mcp", version: "0.2.0" },
      },
    });
  }
  if (method === "notifications/initialized") {
    return;
  }
  if (method === "tools/list") {
    return send({ jsonrpc: "2.0", id, result: { tools: TOOLS } });
  }
  if (method === "tools/call") {
    const toolName = params?.name;
    const args = params?.arguments || {};
    try {
      let result;
      if (toolName === "tox_evaluate_case") {
        result = await evaluateCaseWithLean(args, { certify: Boolean(args.certify_with_lean_kernel) });
      } else if (toolName === "tox_compile_case_proof") {
        result = await evaluateCaseWithLean(args, { certify: true });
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
        result: {
          isError: true,
          content: [{ type: "text", text: `Error: ${err.message}` }],
        },
      });
    }
  }
  if (id !== undefined) {
    send({
      jsonrpc: "2.0",
      id,
      error: { code: -32601, message: `Method not found: ${method}` },
    });
  }
}

const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on("line", (line) => {
  const trimmed = line.trim();
  if (!trimmed) return;
  try {
    const req = JSON.parse(trimmed);
    handleRequest(req);
  } catch (err) {
    send({ jsonrpc: "2.0", id: null, error: { code: -32700, message: `Parse error: ${err.message}` } });
  }
});
