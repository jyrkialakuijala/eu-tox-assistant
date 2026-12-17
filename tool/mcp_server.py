#!/usr/bin/env python3
"""Zero-dependency Model Context Protocol (MCP) JSON-RPC 2.0 stdio server (Phase 0 v2).

All evaluation AND post-response validation execute inside ONE compiled Lean 4 binary
(`toxrules-cli`), eliminating Python/JS rule duplication.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_verifier import (  # noqa: E402
    HAZARD_MAP,
    POLICY_MODE_MAP,
    RED_FLAG_MAP,
    evaluate_case_with_lean,
    lookup_jurisdiction_with_lean,
)
from reply_validator import validate_chatbot_reply  # noqa: E402

CASE_INPUT_SCHEMA = {
    "type": "object",
    "properties": {
        "policy_mode": {"type": "string", "enum": list(POLICY_MODE_MAP), "default": "signpost_only"},
        "country_code": {"type": ["string", "null"]},
        "sub_region_code": {"type": ["string", "null"], "description": "Optional province/state code (e.g. 'QC', 'NU', 'ON' in Canada)."},
        "active_red_flags": {"type": "array", "items": {"type": "string", "enum": list(RED_FLAG_MAP)}},
        "intentional_self_harm": {"type": "boolean"},
        "has_any_symptoms": {"type": ["boolean", "null"]},
        "hazard": {"type": "string", "enum": list(HAZARD_MAP)},
        "max_possible_dose_mg": {"type": ["integer", "null"], "minimum": 0},
        "dose_is_confirmed_upper_bound": {"type": ["boolean", "null"]},
        "min_patient_weight_kg": {"type": ["integer", "null"], "minimum": 1},
        "patient_age_months": {"type": ["integer", "null"], "minimum": 0},
        "hours_since_exposure": {"type": ["integer", "null"], "minimum": 0},
        "is_staggered_or_repeated": {"type": ["boolean", "null"], "description": "Positive polarity: true if staggered/repeated, false if confirmed single acute, null if unknown."},
        "has_prior_paracetamol_24h": {"type": ["boolean", "null"], "description": "Positive polarity: true if any prior paracetamol in past 24h, false if confirmed none."},
        "has_co_ingestants": {"type": ["boolean", "null"], "description": "Positive polarity: true if combination product or co-ingestant present, false if confirmed single ingredient."},
        "has_hepatotoxicity_risk_factors": {"type": ["boolean", "null"], "description": "Positive polarity: true if liver disease/alcohol/malnutrition/CYP2E1 inducers present, false if confirmed absent."},
        "has_choking_or_airway_hazard": {"type": ["boolean", "null"], "description": "Positive polarity: true if choking/gagging/swallowing trouble, false if confirmed absent."},
        "can_swallow_safely": {"type": ["boolean", "null"]},
        "spo2_percent": {"type": ["integer", "null"], "minimum": 0, "maximum": 100},
        "local_minute_of_day": {"type": ["integer", "null"], "minimum": 0, "maximum": 1439},
        "is_australian_or_png_elapid": {"type": ["boolean", "null"]},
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
            "Evaluate & probe a poisoning case via the compiled Lean 4 DecisionEngine (198 jurisdictions, "
            "default policy_mode='signpost_only'). Uses positive-polarity flags, type-safe lay vs clinician "
            "actions, sub-region routing (e.g. Canada QC/NU), and country-specific SBAR alerts."
        ),
        "inputSchema": CASE_INPUT_SCHEMA,
    },
    {
        "name": "tox_compile_case_proof",
        "description": (
            "Synthesize a per-case Lean 4 rule-conformance theorem, compile it live against the precompiled "
            "ToxRules .olean database, and audit #print axioms."
        ),
        "inputSchema": CASE_INPUT_SCHEMA,
    },
    {
        "name": "tox_validate_chatbot_reply",
        "description": (
            "Validate a drafted chatbot reply via the compiled Lean 4 ReplyGuard engine: checks verified "
            "phone allowlist, clause-bounded negation + double-negation ('don't hesitate to give...'), "
            "disposition floor lock, and lay-vs-clinician ICU boundary."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "certified_advice": {"type": "object"},
                "draft_reply": {"type": "string"},
                "audience": {"type": "string", "enum": ["lay", "clinician"], "default": "lay"},
            },
            "required": ["certified_advice", "draft_reply"],
        },
    },
    {
        "name": "tox_lookup_jurisdiction",
        "description": "Look up verified emergency, poison-center, crisis numbers, and Tier-1/Tier-2 status for any of 198 jurisdictions.",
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
                "serverInfo": {"name": "toxrules-lean4-mcp", "version": "0.4.0"},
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
            elif name == "tox_validate_chatbot_reply":
                res = validate_chatbot_reply(
                    args.get("certified_advice") or {},
                    args.get("draft_reply") or "",
                    audience=str(args.get("audience") or "lay"),
                )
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
