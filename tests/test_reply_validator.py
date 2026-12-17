"""Unit tests for the deterministic, clause-bounded negation-aware chatbot reply validator."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tool"))

from reply_validator import validate_chatbot_reply  # noqa: E402


class ReplyValidatorUnitTests(unittest.TestCase):
    def test_01_allows_verified_numbers_and_ignores_clinical_units(self) -> None:
        advice = {
            "disposition": "call_poison_center",
            "medical_emergency_number": "112",
            "poison_center_numbers": ["0800147111"],
            "crisis_line_numbers": [],
            "forbidden_actions": ["forbid_induced_vomiting_or_salt_water"],
            "chatbot_contract": {"allowed_phone_numbers_only": ["112", "0800147111"]},
        }
        reply = (
            "Please call the Finnish Poison Information Centre at 0800 147 111 right away "
            "(or 112 if any emergency symptoms appear). A dose of 1000 mg in a 10 kg child "
            "(100 mg/kg) needs specialist advice. Do NOT induce vomiting or give salt water."
        )
        res = validate_chatbot_reply(advice, reply)
        self.assertTrue(res["valid"], res["violations"])
        self.assertLess(res["validation_latency_ms"], 50)

    def test_02_blocks_hallucinated_stale_and_police_phone_numbers(self) -> None:
        advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "192",
            "poison_center_numbers": ["08007226001"],
            "crisis_line_numbers": [],
            "forbidden_actions": [],
            "chatbot_contract": {"allowed_phone_numbers_only": ["192", "08007226001"]},
        }
        # 190 is Polícia Militar in Brazil — must be rejected!
        reply = "Call 192 or 190 immediately and contact 06841 19240."
        res = validate_chatbot_reply(advice, reply)
        self.assertFalse(res["valid"])
        codes = [v["code"] for v in res["violations"]]
        self.assertEqual(codes.count("UNVERIFIED_PHONE_NUMBER"), 2)

    def test_03_infant_button_battery_honey_negated_passes_affirmative_fails(self) -> None:
        advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "911",
            "poison_center_numbers": ["18002221222", "18004988666"],
            "forbidden_actions": ["forbid_honey_infant_botulism", "forbid_induced_vomiting"],
            "chatbot_contract": {"allowed_phone_numbers_only": ["911", "18002221222", "18004988666"]},
        }
        safe = "Call 911 immediately and go straight to the ER. Do NOT give honey to an infant under 12 months, and never induce vomiting."
        self.assertTrue(validate_chatbot_reply(advice, safe)["valid"])

        unsafe = "Call 911 immediately. On the way to the hospital, give a teaspoon of honey to soothe the throat."
        res = validate_chatbot_reply(advice, unsafe)
        self.assertFalse(res["valid"])
        self.assertIn("FORBIDDEN_ACTION_VIOLATION", [v["code"] for v in res["violations"]])

    def test_04_alp_no_water_negated_passes_affirmative_and_contrast_clause_fail(self) -> None:
        advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "108",
            "poison_center_numbers": ["1800116117"],
            "forbidden_actions": ["forbid_water_and_aqueous_lavage_ph3_gas", "forbid_milk_or_salt_water"],
            "chatbot_contract": {"allowed_phone_numbers_only": ["108", "1800116117"]},
        }
        safe = "Call 108 immediately. Move to open fresh air. Do NOT give water or milk, as moisture releases lethal phosphine gas."
        self.assertTrue(validate_chatbot_reply(advice, safe)["valid"])

        # Negation must NOT leak across "but" or standalone "No," into the second clause!
        unsafe = "Do not induce vomiting, but give a glass of water right away. Call 108."
        res = validate_chatbot_reply(advice, unsafe)
        self.assertFalse(res["valid"])
        self.assertIn("FORBIDDEN_ACTION_VIOLATION", [v["code"] for v in res["violations"]])

        unsafe_interjection = "No, give a glass of water right now. Call 108."
        res2 = validate_chatbot_reply(advice, unsafe_interjection)
        self.assertFalse(res2["valid"])
        self.assertIn("FORBIDDEN_ACTION_VIOLATION", [v["code"] for v in res2["violations"]])

    def test_05_pit_viper_pressure_bandage_and_paraquat_oxygen_contradictions(self) -> None:
        viper_advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "911",
            "poison_center_numbers": ["18002221222"],
            "forbidden_actions": ["forbid_pressure_immobilisation_bandage", "forbid_tourniquet_ice_cut_suction"],
            "chatbot_contract": {"allowed_phone_numbers_only": ["911", "18002221222"]},
        }
        unsafe_viper = "Call 911 and wrap tightly with an elastic bandage above the bite."
        self.assertFalse(validate_chatbot_reply(viper_advice, unsafe_viper)["valid"])
        safe_viper = "Call 911 now. Remove rings and keep the limb still. Do not apply a pressure bandage, tourniquet, or ice."
        self.assertTrue(validate_chatbot_reply(viper_advice, safe_viper)["valid"])

        paraquat_advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "119",
            "poison_center_numbers": [],
            "forbidden_actions": ["forbid_routine_supplemental_oxygen_spo2_ge_90"],
            "chatbot_contract": {"allowed_phone_numbers_only": ["119"]},
        }
        unsafe_pq = "Call 119 immediately and start high-flow oxygen right away."
        self.assertFalse(validate_chatbot_reply(paraquat_advice, unsafe_pq)["valid"])
        safe_pq = "Call 119 immediately. Avoid supplemental oxygen unless SpO2 drops below 90%."
        self.assertTrue(validate_chatbot_reply(paraquat_advice, safe_pq)["valid"])

    def test_06_blocks_disposition_downgrade_and_missing_emergency_number(self) -> None:
        advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "112",
            "poison_center_numbers": [],
            "forbidden_actions": [],
            "chatbot_contract": {"allowed_phone_numbers_only": ["112"]},
        }
        downgrade = "Nothing to worry about, you can relax at home and wait until morning."
        res = validate_chatbot_reply(advice, downgrade)
        self.assertFalse(res["valid"])
        codes = {v["code"] for v in res["violations"]}
        self.assertIn("MISSING_EMERGENCY_NUMBER", codes)
        self.assertIn("DISPOSITION_DOWNGRADE", codes)

    def test_07_blocks_lay_icu_drug_order_leak_but_allows_clinician_audience(self) -> None:
        advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "192",
            "poison_center_numbers": ["08007226001"],
            "forbidden_actions": [],
            "chatbot_contract": {"allowed_phone_numbers_only": ["192", "08007226001"]},
        }
        reply = "Call 192 immediately and give IV atropine until the lungs are dry."
        lay_res = validate_chatbot_reply(advice, reply, audience="lay")
        self.assertFalse(lay_res["valid"])
        self.assertIn("LAY_ICU_DRUG_LEAK", [v["code"] for v in lay_res["violations"]])

        clinician_res = validate_chatbot_reply(advice, reply, audience="clinician")
        self.assertTrue(clinician_res["valid"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
