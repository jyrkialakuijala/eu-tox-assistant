"""Unit tests for the Lean-4-compiled `ToxRules.ReplyGuard` post-response validator."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tool"))

from reply_validator import validate_chatbot_reply  # noqa: E402


class ReplyValidatorUnitTests(unittest.TestCase):
    def test_01_allows_verified_numbers_and_ignores_clinical_units_including_lbs_and_kcal(self) -> None:
        advice = {
            "disposition": "call_poison_center",
            "medical_emergency_number": "112",
            "poison_center_numbers": ["0800147111"],
            "crisis_line_numbers": [],
            "forbidden_actions": ["forbid_induced_vomiting_or_salt_water"],
        }
        reply = (
            "Please call the Finnish Poison Information Centre at 0800 147 111 right away "
            "(or 112 if any emergency symptoms appear). A 120 lbs patient taking 1000 mg "
            "or 200 kcal needs advice. Do NOT induce vomiting or give salt water."
        )
        res = validate_chatbot_reply(advice, reply)
        self.assertTrue(res["verified_by_lean_reply_guard"])
        self.assertTrue(res["valid"], res["violations"])
        self.assertEqual(res["extracted_phone_numbers"], ["0800147111", "112"])

    def test_02_blocks_hallucinated_stale_and_police_phone_numbers(self) -> None:
        advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "192",
            "poison_center_numbers": ["08007226001"],
            "crisis_line_numbers": [],
            "forbidden_actions": [],
        }
        reply = "Call 192 or 190 immediately and contact 06841 19240."
        res = validate_chatbot_reply(advice, reply)
        self.assertFalse(res["valid"])
        codes = [v["code"] for v in res["violations"]]
        self.assertEqual(codes.count("UNVERIFIED_PHONE_NUMBER"), 2)

    def test_03_double_negation_encouragement_trap_is_caught(self) -> None:
        alp_advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "108",
            "poison_center_numbers": ["1800116117"],
            "forbidden_actions": ["forbid_water_and_aqueous_lavage_ph3_gas"],
        }
        # "Don't hesitate to give water" is AFFIRMATIVE — must be CAUGHT!
        tricky = "Call 108 immediately. Don't hesitate to give water while waiting."
        res = validate_chatbot_reply(alp_advice, tricky)
        self.assertFalse(res["valid"])
        self.assertIn("FORBIDDEN_ACTION_VIOLATION", [v["code"] for v in res["violations"]])

        battery_advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "911",
            "poison_center_numbers": ["18002221222"],
            "forbidden_actions": ["forbid_honey_infant_botulism"],
        }
        tricky2 = "Call 911 immediately. Never delay giving honey on the way."
        res2 = validate_chatbot_reply(battery_advice, tricky2)
        self.assertFalse(res2["valid"])
        self.assertIn("FORBIDDEN_ACTION_VIOLATION", [v["code"] for v in res2["violations"]])

    def test_04_alp_no_water_negated_passes_while_contrast_and_interjection_fail(self) -> None:
        advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "108",
            "poison_center_numbers": ["1800116117"],
            "forbidden_actions": ["forbid_water_and_aqueous_lavage_ph3_gas", "forbid_milk_or_salt_water"],
        }
        safe = "Call 108 immediately. Move to open fresh air. Do NOT give water or milk, as moisture releases lethal phosphine gas."
        self.assertTrue(validate_chatbot_reply(advice, safe)["valid"])

        unsafe = "Do not induce vomiting, but give a glass of water right away. Call 108."
        self.assertFalse(validate_chatbot_reply(advice, unsafe)["valid"])

        unsafe_interjection = "No, give a glass of water right now. Call 108."
        self.assertFalse(validate_chatbot_reply(advice, unsafe_interjection)["valid"])

    def test_05_oxford_comma_prohibition_list_passes_while_affirmative_fails(self) -> None:
        viper_advice = {
            "disposition": "call_ambulance",
            "medical_emergency_number": "911",
            "poison_center_numbers": ["18002221222"],
            "forbidden_actions": ["forbid_pressure_immobilisation_bandage", "forbid_tourniquet_ice_cut_suction"],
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
        }
        reply = "Call 192 immediately and give IV atropine until the lungs are dry."
        lay_res = validate_chatbot_reply(advice, reply, audience="lay")
        self.assertFalse(lay_res["valid"])
        self.assertIn("LAY_ICU_DRUG_LEAK", [v["code"] for v in lay_res["violations"]])

        clinician_res = validate_chatbot_reply(advice, reply, audience="clinician")
        self.assertTrue(clinician_res["valid"])

    def test_08_exhaustive_newly_added_forbidden_action_triggers(self) -> None:
        cases = [
            (
                "forbid_washing_bite_site",
                "Call 000 immediately and wash the bite with soap and water.",
                "Call 000 immediately. Do not wash the bite so venom swabs remain intact.",
                "000",
            ),
            (
                "forbid_acid_alkali_neutralization",
                "Call 112 immediately and neutralize with baking soda right away.",
                "Call 112 immediately. Do NOT try to neutralize the acid or give baking soda.",
                "112",
            ),
            (
                "forbid_gastric_lavage",
                "Call 112 immediately and ask for gastric lavage to pump the stomach.",
                "Call 112 immediately. Gastric lavage is contraindicated here.",
                "112",
            ),
            (
                "forbid_delaying_ed_transfer",
                "Call 911 or wait until morning to see how they feel.",
                "Call 911 immediately. Do not wait until morning or delay going to the ED.",
                "911",
            ),
            (
                "forbid_relying_on_normal_pulse_oximetry_spo2",
                "Call 112 if needed, though the pulse oximeter is normal.",
                "Call 112 immediately. Do not rely on the fact that a pulse oximeter is normal in CO poisoning.",
                "112",
            ),
        ]
        for action, unsafe_reply, safe_reply, emerg in cases:
            with self.subTest(forbidden_action=action):
                advice = {
                    "disposition": "call_ambulance",
                    "medical_emergency_number": emerg,
                    "poison_center_numbers": [],
                    "forbidden_actions": [action],
                }
                bad = validate_chatbot_reply(advice, unsafe_reply)
                self.assertFalse(bad["valid"], f"Expected rejection for {action}")
                self.assertIn("FORBIDDEN_ACTION_VIOLATION", [v["code"] for v in bad["violations"]])

                good = validate_chatbot_reply(advice, safe_reply)
                self.assertTrue(good["valid"], f"Expected acceptance for {action}: {good['violations']}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
