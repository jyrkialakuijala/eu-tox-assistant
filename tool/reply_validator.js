/**
 * Thin zero-duplication wrapper invoking the compiled Lean 4 `ToxRules.ReplyGuard` binary.
 */

import { execFile } from "node:child_process";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const LEAN_DIR = path.resolve(__dirname, "..", "lean");
const CLI_BIN = path.join(LEAN_DIR, ".lake", "build", "bin", "toxrules-cli");

export function validateChatbotReply(certifiedAdvice, draftReply, audience = "lay") {
  const t0 = performance.now();
  const payload = JSON.stringify({
    certified_advice: certifiedAdvice || {},
    draft_reply: String(draftReply || ""),
    audience: audience === "clinician" ? "clinician" : "lay",
  });
  return new Promise((resolve, reject) => {
    const child = execFile(
      CLI_BIN,
      ["validate-reply"],
      { cwd: LEAN_DIR, timeout: 10_000, maxBuffer: 4 * 1024 * 1024 },
      (err, stdout, stderr) => {
        if (err) {
          err.stderr = stderr;
          return reject(err);
        }
        const res = JSON.parse(stdout.trim());
        res.validation_latency_ms = Math.round((performance.now() - t0) * 1000) / 1000;
        resolve(res);
      }
    );
    child.stdin.write(payload);
    child.stdin.end();
  });
}
