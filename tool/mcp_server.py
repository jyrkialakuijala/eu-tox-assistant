#!/usr/bin/env python3
"""Zero-dependency Model Context Protocol (MCP) JSON-RPC 2.0 stdio server (Python 3).

Exposes the formally verified 198-jurisdiction Lean 4 `ToxRules` decision & per-case proof
compiler to AI chatbots (Gemini, Claude, Grok, ChatGPT MCP hosts).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_verifier import (  # noqa: E402
    HAZARD_MAP,
    RED_FLAG_MAP,
    evaluate_case_with_lean,
    lookup_jurisdiction_with_lean,
)

CASE_INPUT_SCHEMA = {
    "type": "object",
    "properties": {
        "country_code": {"type": ["string", "null"]},
        "active_red_flags": {"type": "array", "items": {"type": "string", "enum": list(RED_FLAG_MAP)}},
        "intentional_self_harm": {"type": "boolean"},
        "has_any_symptoms": {"type": ["boolean", "null"]},
        "hazard": {"type": "string", "enum": list(HAZARD_MAP)},
        "max_possible_dose_mg": {"type": ["integer", "null"], "minimum": 0},
        "min_patient_weight_kg": {"type": ["integer", "null"], "minimum": 1},
        "patient_age_months": {"type": ["integer", "null"], "minimum": 0},
        "hours_since_exposure": {"type": ["integer", "null"], "minimum": 0},
        "can_swallow_safely": {"type": ["boolean", "null"]},
        "spo2_percent": {"type": ["integer", "null"], "minimum": 0, "maximum": 100},
        "local_minute_of_day": {"type": ["integer", "null"], "minimum": 0, "maximum": 1439},
        "is_australian_or_png_elapid": {"type": "boolean"},
        "is_box_jellyfish": {"type": "boolean"},
        "qrs_widened": {"type": "boolean"},
        "certify_with_lean_kernel": {"type": "boolean"},
    },
    "required": ["hazard"],
}

TOOLS = [
    {
        "name": "tox_evaluate_case",
        "description": (
            "Evaluate & probe a poisoning case against the formally verified 198-jurisdiction Lean 4 "
            "ToxRules database. Returns call_ambulance, go_to_emergency_dept, call_poison_center, "
            "monitor_at_home, or probe_and_advise with verified phone numbers and forbidden actions."
        ),
        "inputSchema": CASE_INPUT_SCHEMA,
    },
    {
        "name": "tox_compile_case_proof",
        "description": (
            "Synthesize a per-case Lean 4 theorem, compile it live with the Lean 4 kernel against the "
            "precompiled ToxRules .olean database, audit #print axioms, and return the kernel certificate."
        ),
        "inputSchema": CASE_INPUT_SCHEMA,
    },
    {
        "name": "tox_lookup_jurisdiction",
        "description": "Look up verified emergency, poison-center, and crisis numbers for any of 198 jurisdictions.",
        "inputSchema": {
            "type": "object",
            "properties": {"country_code": {"type": "string"}},
            "required": ["country_code"],
        },
    },
]


def _send(obj: dict) -> None:
    sys.stdout.write(json.dumps(obj) + "\n")
    sys.stdout.flush()


def handle_request(req: dict) -> None:
    req_id = req.get("id")
    method = req.get("method")
    params = req.get("params") or {}

    if method == "initialize":
        _send({
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": "2024-11-05",
                "capabilities": {"tools": {}},
                "serverInfo": {"name": "toxrules-lean4-mcp", "version": "0.2.0"},
            },
        })
        return
    if method == "notifications/initialized":
        return
    if method == "tools/list":
        _send({"jsonrpc": "2.0", "id": req_id, "result": {"tools": TOOLS}})
        return
    if method == "tools/call":
        name = params.get("name")
        args = params.get("arguments") or {}
        try:
            if name == "tox_evaluate_case":
                res = evaluate_case_with_lean(args, certify=bool(args.get("certify_with_lean_kernel", False)))
            elif name == "tox_compile_case_proof":
                res = evaluate_case_with_lean(args, certify=True)
            elif name == "tox_lookup_jurisdiction":
                res = lookup_jurisdiction_with_lean(args.get("country_code", ""))
            else:
                raise ValueError(f"Unknown tool: {name}")
            _send({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "content": [{"type": "text", "text": json.dumps(res, indent=2)}],
                    "structuredContent": res,
                },
            })
        except Exception as exc:
            _send({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {"isError": True, "content": [{"type": "text", "text": f"Error: {exc}"}]},
            })
        return
    if req_id is not None:
        _send({"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Method not found: {method}"}})


def main() -> None:
    for line in sys.stdin:
        trimmed = line.strip()
        if not trimmed:
            continue
        try:
            handle_request(json.loads(trimmed))
        except Exception as exc:
            _send({"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": f"Parse error: {exc}"}})


if __name__ == "__main__":
    main()
