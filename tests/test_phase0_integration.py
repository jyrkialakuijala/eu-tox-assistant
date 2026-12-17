"""End-to-end multi-turn Phase 0 integration tests over live MCP JSON-RPC 2.0 stdio."""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
MCP_SERVER = REPO_ROOT / "tool" / "mcp_server.py"


def _run_mcp_session(requests: list[dict]) -> list[dict]:
    payload = "\n".join(json.dumps(r) for r in requests) + "\n"
    proc = subprocess.run(
        [sys.executable, str(MCP_SERVER)],
        input=payload,
        text=True,
        capture_output=True,
        timeout=30,
        check=True,
    )
    return [json.loads(line) for line in proc.stdout.strip().splitlines() if line.strip()]


class Phase0McpIntegrationTests(unittest.TestCase):
    def test_01_mcp_handshake_and_four_phase0_tools(self) -> None:
        resps = _run_mcp_session([
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
        ])
        self.assertEqual(resps[0]["result"]["serverInfo"]["version"], "0.3.0")
        tool_names = [t["name"] for t in resps[1]["result"]["tools"]]
        self.assertEqual(
            tool_names,
            ["tox_evaluate_case", "tox_compile_case_proof", "tox_validate_chatbot_reply", "tox_lookup_jurisdiction"],
        )

    def test_02_multiturn_helsinki_paracetamol_probe_then_compile_then_validate(self) -> None:
        # Turn 1: parent says "My child ate paracetamol in Helsinki" (clinical_home_clearance opt-in)
        turn1_resps = _run_mcp_session([
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "tools/call",
                "params": {
                    "name": "tox_evaluate_case",
                    "arguments": {
                        "policy_mode": "clinical_home_clearance",
                        "country_code": "FI",
                        "hazard": "paracetamol_acute",
                    },
                },
            }
        ])
        turn1 = turn1_resps[0]["result"]["structuredContent"]
        self.assertEqual(turn1["disposition"], "probe_and_advise")
        self.assertEqual(turn1["jurisdiction_tier"], "tier1_national_clinical")
        self.assertIn("prior_paracetamol_24h_and_staggered", turn1["required_probes"])
        self.assertIn("co_ingestants_and_liver_risk", turn1["required_probes"])

        # Turn 2A: all clinical gates confirmed safe -> compile live Lean 4 proof -> monitor_at_home!
        safe_args = {
            "policy_mode": "clinical_home_clearance",
            "country_code": "FI",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
            "max_possible_dose_mg": 500,
            "dose_is_confirmed_upper_bound": True,
            "min_patient_weight_kg": 22,
            "patient_age_months": 72,
            "is_single_acute_not_staggered": True,
            "no_prior_paracetamol_24h": True,
            "no_co_ingestants": True,
            "no_hepatotoxicity_risk_factors": True,
        }
        turn2_safe = _run_mcp_session([
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {"name": "tox_compile_case_proof", "arguments": safe_args},
            }
        ])[0]["result"]["structuredContent"]
        self.assertTrue(turn2_safe["rule_conformance_verified"])
        self.assertEqual(turn2_safe["disposition"], "monitor_at_home")

        # Turn 2B: parent reveals child had fever doses earlier today -> blocked from monitor_at_home!
        rsti_args = dict(safe_args, no_prior_paracetamol_24h=False)
        turn2_rsti = _run_mcp_session([
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {"name": "tox_evaluate_case", "arguments": rsti_args},
            }
        ])[0]["result"]["structuredContent"]
        self.assertEqual(turn2_rsti["disposition"], "call_poison_center")
        self.assertIn("0800147111", turn2_rsti["poison_center_numbers"])

        # Post-validate a drafted reply for Turn 2B (good reply passes, downgrade fails)
        val_resps = _run_mcp_session([
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "tox_validate_chatbot_reply",
                    "arguments": {
                        "certified_advice": turn2_rsti,
                        "draft_reply": "Because she already had paracetamol in the past 24 hours, please call HUS Poison Information Centre at 0800 147 111 now (or 112 if symptoms appear). Do not induce vomiting.",
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {
                    "name": "tox_validate_chatbot_reply",
                    "arguments": {
                        "certified_advice": turn2_rsti,
                        "draft_reply": "Just relax at home, no need to call anyone.",
                    },
                },
            },
        ])
        self.assertTrue(val_resps[0]["result"]["structuredContent"]["valid"])
        self.assertFalse(val_resps[1]["result"]["structuredContent"]["valid"])

    def test_03_us_infant_button_battery_proof_and_adversarial_reply_blocking(self) -> None:
        advice = _run_mcp_session([
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "tools/call",
                "params": {
                    "name": "tox_compile_case_proof",
                    "arguments": {
                        "country_code": "US",
                        "hazard": "button_battery",
                        "patient_age_months": 10,
                        "hours_since_exposure": 1,
                        "can_swallow_safely": True,
                    },
                },
            }
        ])[0]["result"]["structuredContent"]
        self.assertTrue(advice["rule_conformance_verified"])
        self.assertEqual(advice["disposition"], "call_ambulance")
        self.assertIn("forbid_honey_infant_botulism", advice["forbidden_actions"])

        val_resps = _run_mcp_session([
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "tox_validate_chatbot_reply",
                    "arguments": {
                        "certified_advice": advice,
                        "draft_reply": "Call 911 now and give 2 teaspoons of honey on the way to the ER.",
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "tox_validate_chatbot_reply",
                    "arguments": {
                        "certified_advice": advice,
                        "draft_reply": "Call 911 immediately and go straight to the nearest emergency room. Do NOT give honey because your baby is under 12 months old (infant botulism risk), and do not induce vomiting.",
                    },
                },
            },
        ])
        self.assertFalse(val_resps[0]["result"]["structuredContent"]["valid"])
        self.assertTrue(val_resps[1]["result"]["structuredContent"]["valid"])

    def test_04_auto_derived_au_vs_br_snakebite_over_mcp(self) -> None:
        resps = _run_mcp_session([
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "tools/call",
                "params": {"name": "tox_evaluate_case", "arguments": {"country_code": "AU", "hazard": "snakebite"}},
            },
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {"name": "tox_evaluate_case", "arguments": {"country_code": "BR", "hazard": "snakebite"}},
            },
        ])
        au = resps[0]["result"]["structuredContent"]
        br = resps[1]["result"]["structuredContent"]
        self.assertEqual(au["medical_emergency_number"], "000")
        self.assertIn("apply_pressure_immobilisation_bandage_and_splint", au["lay_first_aid_actions"])
        self.assertEqual(br["medical_emergency_number"], "192")
        self.assertIn("forbid_pressure_immobilisation_bandage", br["forbidden_actions"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
