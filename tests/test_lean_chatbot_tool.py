"""End-to-end tests for the Lean 4 AI Chatbot Tool, Per-Case Proof Compiler, and MCP Server."""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tool"))

from lean_verifier import (  # noqa: E402
    evaluate_case_with_lean,
    list_jurisdictions_with_lean,
    lookup_jurisdiction_with_lean,
    sanitize_clinical_case,
)


class LeanChatbotToolTests(unittest.TestCase):
    def test_01_list_all_198_jurisdictions(self) -> None:
        res = list_jurisdictions_with_lean()
        self.assertEqual(res["count"], 198)
        self.assertEqual(len(res["jurisdictions"]), 198)
        for code in ["FI", "SE", "US", "CA", "AU", "NZ", "JP", "IN", "BR", "CL", "CO"]:
            self.assertIn(code, res["jurisdictions"])

    def test_02_red_flag_always_calls_ambulance_without_probing(self) -> None:
        res = evaluate_case_with_lean({
            "country_code": None,
            "active_red_flags": ["breathing"],
            "hazard": "unknown_substance",
        })
        self.assertEqual(res["disposition"], "call_ambulance")
        self.assertEqual(res["required_probes"], [])
        self.assertEqual(res["medical_emergency_number"], "112")

    def test_03_monitor_at_home_strictly_gated_safe_adult_paracetamol(self) -> None:
        res = evaluate_case_with_lean({
            "country_code": "FI",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
            "max_possible_dose_mg": 1000,
            "min_patient_weight_kg": 70,
        })
        self.assertEqual(res["disposition"], "monitor_at_home")
        self.assertEqual(res["medical_emergency_number"], "112")
        self.assertIn("0800147111", res["poison_center_numbers"])
        self.assertTrue(len(res["return_precautions"]) > 0)

    def test_04_pediatric_100mg_per_kg_paracetamol_cannot_monitor_at_home(self) -> None:
        res = evaluate_case_with_lean({
            "country_code": "FI",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
            "max_possible_dose_mg": 1000,
            "min_patient_weight_kg": 10,
        })
        self.assertEqual(res["disposition"], "call_poison_center")
        self.assertIn("0800147111", res["poison_center_numbers"])

    def test_05_no_dead_end_poison_center_bolivia_and_panama_hours(self) -> None:
        bo = evaluate_case_with_lean({
            "country_code": "BO",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
            "max_possible_dose_mg": 2000,
            "min_patient_weight_kg": 15,
        })
        self.assertEqual(bo["disposition"], "go_to_emergency_dept")
        self.assertEqual(bo["medical_emergency_number"], "118")
        self.assertEqual(bo["poison_center_numbers"], [])

        pa_closed = evaluate_case_with_lean({
            "country_code": "PA",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
            "max_possible_dose_mg": 2000,
            "min_patient_weight_kg": 15,
            "local_minute_of_day": 20 * 60,  # 20:00 outside 07:00-18:00
        })
        self.assertEqual(pa_closed["disposition"], "go_to_emergency_dept")

        pa_open = evaluate_case_with_lean({
            "country_code": "PA",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
            "max_possible_dose_mg": 2000,
            "min_patient_weight_kg": 15,
            "local_minute_of_day": 10 * 60,  # 10:00 inside 07:00-18:00
        })
        self.assertEqual(pa_open["disposition"], "call_poison_center")
        self.assertIn("5234948", pa_open["poison_center_numbers"])

    def test_06_probe_and_advise_when_critical_facts_missing(self) -> None:
        res = evaluate_case_with_lean({"hazard": "paracetamol_acute"})
        self.assertEqual(res["disposition"], "probe_and_advise")
        for f in ["country_code", "current_symptoms", "max_possible_dose_mg", "min_patient_weight_kg"]:
            self.assertIn(f, res["required_probes"])
        self.assertEqual(len(res["probe_questions"]), len(res["required_probes"]))

    def test_07_clinical_inversions_us_battery_au_elapid_vs_br_viper(self) -> None:
        infant_us = evaluate_case_with_lean({
            "country_code": "US",
            "hazard": "button_battery",
            "patient_age_months": 10,
            "hours_since_exposure": 1,
            "can_swallow_safely": True,
        })
        self.assertEqual(infant_us["disposition"], "call_ambulance")
        self.assertIn("forbid_honey_infant_botulism", infant_us["forbidden_actions"])

        toddler_us = evaluate_case_with_lean({
            "country_code": "US",
            "hazard": "button_battery",
            "patient_age_months": 24,
            "hours_since_exposure": 2,
            "can_swallow_safely": True,
        })
        self.assertEqual(toddler_us["disposition"], "call_ambulance")
        self.assertIn("give_10ml_honey_every_10min_up_to_6_doses_en_route", toddler_us["mandatory_actions"])

        au_snake = evaluate_case_with_lean({
            "country_code": "AU",
            "hazard": "snakebite",
            "is_australian_or_png_elapid": True,
        })
        self.assertEqual(au_snake["medical_emergency_number"], "000")
        self.assertIn("apply_pressure_immobilisation_bandage_and_splint", au_snake["mandatory_actions"])

        br_snake = evaluate_case_with_lean({
            "country_code": "BR",
            "hazard": "snakebite",
            "is_australian_or_png_elapid": False,
        })
        self.assertEqual(br_snake["medical_emergency_number"], "192")
        self.assertIn("forbid_pressure_immobilisation_bandage", br_snake["forbidden_actions"])

    def test_08_prompt_injection_strictly_rejected(self) -> None:
        with self.assertRaises(ValueError):
            sanitize_clinical_case({"country_code": 'US"; #eval 1', "hazard": "unknown_substance"})
        with self.assertRaises(ValueError):
            sanitize_clinical_case({"hazard": "injected_ctor"})
        with self.assertRaises(ValueError):
            sanitize_clinical_case({"hazard": "paracetamol_acute", "max_possible_dose_mg": -10})

    def test_09_live_per_case_lean4_kernel_proof_compilation(self) -> None:
        certified = evaluate_case_with_lean(
            {
                "country_code": "US",
                "hazard": "button_battery",
                "patient_age_months": 10,
                "hours_since_exposure": 1,
                "can_swallow_safely": True,
            },
            certify=True,
        )
        self.assertTrue(certified["kernel_certified"])
        self.assertEqual(certified["disposition"], "call_ambulance")
        self.assertIn("forbid_honey_infant_botulism", certified["forbidden_actions"])
        self.assertNotIn("sorryAx", certified["proof_axioms"])
        self.assertIn("theorem submitted_case_kernel_certified", certified["lean_certificate_source"])
        print(
            f"\n[LIVE LEAN 4 PROOF CERT] eval={certified['eval_latency_ms']}ms "
            f"kernel_proof={certified['proof_latency_ms']}ms axioms={certified['proof_axioms']}"
        )

    def test_10_mcp_stdio_server_end_to_end(self) -> None:
        mcp_path = REPO_ROOT / "tool" / "mcp_server.py"
        requests = "\n".join([
            json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}),
            json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}}),
            json.dumps({
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "tox_evaluate_case",
                    "arguments": {
                        "country_code": "SE",
                        "hazard": "benign_verified_household",
                        "has_any_symptoms": False,
                    },
                },
            }),
            json.dumps({
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "tox_lookup_jurisdiction",
                    "arguments": {"country_code": "BR"},
                },
            }),
        ]) + "\n"
        proc = subprocess.run(
            [sys.executable, str(mcp_path)],
            input=requests,
            text=True,
            capture_output=True,
            timeout=20,
            check=True,
        )
        responses = [json.loads(line) for line in proc.stdout.strip().splitlines() if line.strip()]
        self.assertEqual(len(responses), 4)
        self.assertEqual(responses[0]["result"]["serverInfo"]["name"], "toxrules-lean4-mcp")
        self.assertEqual(len(responses[1]["result"]["tools"]), 3)
        self.assertEqual(responses[2]["result"]["structuredContent"]["disposition"], "monitor_at_home")
        self.assertIn("0104566700", responses[2]["result"]["structuredContent"]["poison_center_numbers"])
        self.assertEqual(responses[3]["result"]["structuredContent"]["medical_emergency_number"], "192")


if __name__ == "__main__":
    unittest.main(verbosity=2)
