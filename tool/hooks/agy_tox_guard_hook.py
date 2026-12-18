#!/usr/bin/env python3
"""Antigravity & Claude Code Lifecycle Hook for ToxRules (Lean 4).

Supports Antigravity's camelCase protojson hook contract (`.agents/hooks.json`):
- `PreToolUse`: Enforces `policy_mode = "signpost_only"` (denies unauthorized
  `clinical_home_clearance` calls unless `TOXRULES_ALLOW_HOME_CLEARANCE=1` is set)
  and blocks unsafe prompt-injection patterns in `tox_*` MCP tool arguments.
- `PostInvocation`: Reads the latest `tox_evaluate_case` advice + assistant draft
  reply from `transcriptPath` (JSONL), validates the draft inside Lean 4
  `ReplyGuard`, and returns `terminationBehavior: "force_continue"` with a
  structured `systemMessage` repair directive whenever a safety violation occurs.

Never outputs unrecognized top-level keys (strict protojson compliance).
"""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path
from typing import Any

TOOL_DIR = Path(__file__).resolve().parent.parent
if str(TOOL_DIR) not in sys.path:
    sys.path.insert(0, str(TOOL_DIR))

from reply_validator import validate_chatbot_reply  # noqa: E402


def _handle_pre_tool_use(payload: dict[str, Any]) -> dict[str, Any]:
    tool_call = payload.get("toolCall") or {}
    name = str(tool_call.get("name") or "")
    args = tool_call.get("args") or {}

    if not any(tok in name for tok in ("tox_evaluate_case", "tox_compile_case_proof")):
        return {"decision": "allow"}

    allow_home = os.environ.get("TOXRULES_ALLOW_HOME_CLEARANCE") == "1"
    if not allow_home and args.get("policy_mode") == "clinical_home_clearance":
        return {
            "decision": "deny",
            "reason": (
                "ToxRules policy lock: policy_mode='clinical_home_clearance' is disabled "
                "until prospective clinical validation. Re-run with policy_mode='signpost_only'."
            ),
        }

    # Belt-and-suspenders check on country_code / sub_region_code characters
    for field in ("country_code", "sub_region_code"):
        val = args.get(field)
        if isinstance(val, str) and (not val.isalpha() or len(val) > 3):
            return {
                "decision": "deny",
                "reason": f"Invalid {field}='{val}': must be a 2-3 letter ISO code.",
            }

    return {"decision": "allow"}


def _extract_latest_advice_and_reply(transcript_path: str) -> tuple[dict[str, Any] | None, str | None]:
    path = Path(transcript_path)
    if not path.is_file():
        return None, None

    latest_advice: dict[str, Any] | None = None
    latest_reply: str | None = None

    for raw in path.read_text(encoding="utf-8").splitlines():
        raw = raw.strip()
        if not raw:
            continue
        try:
            entry = json.loads(raw)
        except json.JSONDecodeError:
            continue
        # Support both Antigravity-style step records and generic transcript records
        if entry.get("type") == "tool_result" and entry.get("toolName") in (
            "tox_evaluate_case",
            "tox_compile_case_proof",
        ):
            content = entry.get("structuredContent") or entry.get("result")
            if isinstance(content, dict) and "disposition" in content:
                latest_advice = content
        elif entry.get("type") == "assistant_message" and isinstance(entry.get("text"), str):
            latest_reply = entry["text"]

    return latest_advice, latest_reply


def _handle_post_invocation(payload: dict[str, Any]) -> dict[str, Any]:
    transcript_path = payload.get("transcriptPath")
    if not isinstance(transcript_path, str) or not transcript_path:
        return {"injectSteps": [], "terminationBehavior": ""}

    advice, reply = _extract_latest_advice_and_reply(transcript_path)
    if advice is None or not reply:
        return {"injectSteps": [], "terminationBehavior": ""}

    res = validate_chatbot_reply(advice, reply, audience="lay")
    if res.get("valid"):
        return {"injectSteps": [], "terminationBehavior": ""}

    violation_summary = "; ".join(
        f"{v['code']}: {v['detail']}" for v in res.get("violations") or []
    )
    return {
        "injectSteps": [
            {
                "systemMessage": {
                    "systemMessage": (
                        "STOP: Your previous reply FAILED Lean 4 ReplyGuard validation "
                        f"({violation_summary}). Allowed phone numbers: "
                        f"{res.get('allowed_phone_numbers', [])}. "
                        "Rewrite the response immediately obeying the certified advice."
                    )
                }
            }
        ],
        "terminationBehavior": "force_continue",
    }


def main() -> int:
    raw = sys.stdin.read().strip()
    if not raw:
        sys.stdout.write("{}\n")
        return 0
    payload = json.loads(raw)
    event = payload.get("hookEventName")
    if event == "PreToolUse":
        out = _handle_pre_tool_use(payload)
    elif event == "PostInvocation":
        out = _handle_post_invocation(payload)
    else:
        out = {}
    sys.stdout.write(json.dumps(out) + "\n")
    sys.stdout.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
