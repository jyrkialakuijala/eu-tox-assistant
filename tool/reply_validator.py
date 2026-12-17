"""Thin zero-duplication wrapper invoking the compiled Lean 4 `ToxRules.ReplyGuard` binary."""

from __future__ import annotations

import json
import subprocess
import time
from typing import Any

from lean_verifier import CLI_BIN, LEAN_DIR, _lean_env


def validate_chatbot_reply(
    certified_advice: dict[str, Any],
    draft_reply: str,
    audience: str = "lay",
) -> dict[str, Any]:
    """Validate a chatbot's drafted reply using the compiled Lean 4 `ToxRules.ReplyGuard` engine."""
    t0 = time.monotonic()
    payload = {
        "certified_advice": certified_advice or {},
        "draft_reply": str(draft_reply or ""),
        "audience": "clinician" if audience == "clinician" else "lay",
    }
    proc = subprocess.run(
        [str(CLI_BIN), "validate-reply"],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        cwd=str(LEAN_DIR),
        env=_lean_env(),
        check=True,
        timeout=10,
    )
    res = json.loads(proc.stdout.strip())
    res["validation_latency_ms"] = round((time.monotonic() - t0) * 1000, 3)
    return res
