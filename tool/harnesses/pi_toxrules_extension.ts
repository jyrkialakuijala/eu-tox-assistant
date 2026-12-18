/**
 * Reference Pi Coding Agent Extension for ToxRules (Lean 4).
 *
 * Idiomatic Pi pattern: invokes the native compiled `toxrules-cli` binary
 * directly over stdio (~40 ms, zero daemon) instead of running a persistent
 * MCP server, registers `tox_evaluate_case` and `tox_validate_chatbot_reply`,
 * and enforces the `signpost_only` policy lock in `tool_call`.
 *
 * Copy to `.pi/extensions/toxrules.ts` or `~/.pi/agent/extensions/toxrules.ts`.
 */

import { execFileSync } from "node:child_process";
import path from "node:path";

const CLI_BIN =
  process.env.TOXRULES_CLI_BIN ??
  path.resolve(process.cwd(), "lean/.lake/build/bin/toxrules-cli");

function runToxCli(args: string[], stdinObj?: unknown): Record<string, unknown> {
  const stdout = execFileSync(CLI_BIN, args, {
    input: stdinObj !== undefined ? JSON.stringify(stdinObj) : undefined,
    encoding: "utf8",
    timeout: 10_000,
  });
  return JSON.parse(stdout.trim());
}

export default function toxRulesPiExtension(pi: any) {
  let latestAdvice: Record<string, unknown> | null = null;

  pi.registerTool({
    name: "tox_evaluate_case",
    label: "ToxRules Evaluate",
    description:
      "Evaluate a poisoning/exposure case with the compiled Lean 4 DecisionEngine (198 jurisdictions, default signpost_only).",
    async execute(_toolCallId: string, params: Record<string, unknown>) {
      const safeParams = { ...params };
      if (process.env.TOXRULES_ALLOW_HOME_CLEARANCE !== "1") {
        safeParams.policy_mode = "signpost_only";
      }
      const advice = runToxCli([], safeParams);
      latestAdvice = advice;
      return {
        content: [{ type: "text", text: JSON.stringify(advice, null, 2) }],
        details: advice,
      };
    },
  });

  pi.registerTool({
    name: "tox_validate_chatbot_reply",
    label: "ToxRules ReplyGuard",
    description:
      "Validate a drafted user reply inside the compiled Lean 4 ReplyGuard engine before presenting it.",
    async execute(_toolCallId: string, params: Record<string, unknown>) {
      const advice = (params.certified_advice as Record<string, unknown>) ?? latestAdvice ?? {};
      const result = runToxCli(["validate-reply"], {
        certified_advice: advice,
        draft_reply: String(params.draft_reply ?? ""),
        audience: String(params.audience ?? "lay"),
      });
      return {
        content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
        details: result,
      };
    },
  });

  // Policy-lock hook: block unauthorized clinical_home_clearance calls before execution
  pi.on("tool_call", async (event: any) => {
    if (
      event?.toolName === "tox_evaluate_case" &&
      process.env.TOXRULES_ALLOW_HOME_CLEARANCE !== "1" &&
      event?.input?.policy_mode === "clinical_home_clearance"
    ) {
      return {
        block: true,
        reason: "ToxRules policy lock: policy_mode='clinical_home_clearance' requires explicit opt-in.",
      };
    }
    return undefined;
  });
}
