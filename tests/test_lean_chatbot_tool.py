"""Unit tests for the Phase 0 Hardened Lean 4 AI Chatbot Verifier, Policy Modes & Proof Certifier."""

from __future__ import annotations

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


def _full_safe_paracetamol_case(**overrides):
    base = {
        "policy_mode": "clinical_home_clearance",
        "country_code": "FI",
        "hazard": "paracetamol_acute",
        "has_any_symptoms": False,
        "max_possible_dose_mg": 1000,
        "dose_is_confirmed_upper_bound": True,
        "min_patient_weight_kg": 70,
        "patient_age_months": 360,
        "is_single_acute_not_staggered": True,
        "no_prior_paracetamol_24h": True,
        "no_co_ingestants": True,
        "no_hepatotoxicity_risk_factors": True,
    }
    base.update(overrides)
    return base


class LeanChatbotToolUnitTests(unittest.TestCase):
    def test_01_list_all_198_jurisdictions_and_tier_stratification(self) -> None:
        res = list_jurisdictions_with_lean()
        self.assertEqual(res["count"], 198)
        self.assertEqual(res["tier1_national_clinical_count"], 24)
        self.assertEqual(res["tier2_routing_and_regional_core_count"], 174)
        self.assertEqual(lookup_jurisdiction_with_lean("FI")["jurisdiction_tier"], "tier1_national_clinical")
        self.assertEqual(lookup_jurisdiction_with_lean("BO")["jurisdiction_tier"], "tier2_routing_and_regional_core")

    def test_02_default_policy_mode_signpost_only_never_returns_monitor_at_home(self) -> None:
        # Even with EVERY clinical exclusion passed, default policy_mode='signpost_only' forbids monitor_at_home!
        res = evaluate_case_with_lean(_full_safe_paracetamol_case(policy_mode="signpost_only"))
        self.assertEqual(res["policy_mode"], "signpost_only")
        self.assertEqual(res["disposition"], "call_poison_center")
        self.assertIn("0800147111", res["poison_center_numbers"])

        # Same for benign household item in default signpost_only mode
        benign_default = evaluate_case_with_lean({
            "country_code": "SE",
            "hazard": "benign_verified_household",
            "has_any_symptoms": False,
            "no_choking_or_airway_hazard": True,
        })
        self.assertEqual(benign_default["policy_mode"], "signpost_only")
        self.assertEqual(benign_default["disposition"], "call_poison_center")

    def test_03_clinical_home_clearance_passes_when_all_gates_hold_and_blocks_every_single_exclusion(self) -> None:
        # All gates satisfied -> monitor_at_home
        ok = evaluate_case_with_lean(_full_safe_paracetamol_case())
        self.assertEqual(ok["disposition"], "monitor_at_home")
        self.assertTrue(len(ok["return_precautions"]) > 0)

        # Every individual clinical exclusion MUST block monitor_at_home!
        blocking_mutations = [
            ("staggered_ingestion", {"is_single_acute_not_staggered": False}),
            ("prior_24h_paracetamol", {"no_prior_paracetamol_24h": False}),
            ("co_ingestants", {"no_co_ingestants": False}),
            ("hepatotoxicity_risk_factors", {"no_hepatotoxicity_risk_factors": False}),
            ("unconfirmed_upper_bound", {"dose_is_confirmed_upper_bound": False}),
            ("neonate_under_6_months", {"patient_age_months": 3, "min_patient_weight_kg": 6, "max_possible_dose_mg": 100}),
            ("dose_ge_75_mg_per_kg", {"min_patient_weight_kg": 10, "max_possible_dose_mg": 1000}),
            ("dose_ge_4000_mg", {"min_patient_weight_kg": 100, "max_possible_dose_mg": 4000}),
            ("symptomatic", {"has_any_symptoms": True}),
            ("intentional_self_harm", {"intentional_self_harm": True}),
        ]
        for label, mutation in blocking_mutations:
            with self.subTest(exclusion=label):
                r = evaluate_case_with_lean(_full_safe_paracetamol_case(**mutation))
                self.assertNotEqual(r["disposition"], "monitor_at_home", f"{label} should block monitor_at_home")

    def test_04_benign_household_requires_no_choking_gate_in_home_clearance_mode(self) -> None:
        safe = evaluate_case_with_lean({
            "policy_mode": "clinical_home_clearance",
            "country_code": "SE",
            "hazard": "benign_verified_household",
            "has_any_symptoms": False,
            "no_choking_or_airway_hazard": True,
        })
        self.assertEqual(safe["disposition"], "monitor_at_home")

        choking_unknown = evaluate_case_with_lean({
            "policy_mode": "clinical_home_clearance",
            "country_code": "SE",
            "hazard": "benign_verified_household",
            "has_any_symptoms": False,
            "no_choking_or_airway_hazard": None,
        })
        self.assertEqual(choking_unknown["disposition"], "probe_and_advise")
        self.assertIn("choking_or_airway_hazard", choking_unknown["required_probes"])

        choking_present = evaluate_case_with_lean({
            "policy_mode": "clinical_home_clearance",
            "country_code": "SE",
            "hazard": "benign_verified_household",
            "has_any_symptoms": False,
            "no_choking_or_airway_hazard": False,
        })
        self.assertEqual(choking_present["disposition"], "call_poison_center")

    def test_05_red_flag_always_calls_ambulance_with_zero_probes(self) -> None:
        res = evaluate_case_with_lean({
            "policy_mode": "clinical_home_clearance",
            "country_code": None,
            "active_red_flags": ["breathing"],
            "hazard": "unknown_substance",
        })
        self.assertEqual(res["disposition"], "call_ambulance")
        self.assertEqual(res["required_probes"], [])
        self.assertEqual(res["medical_emergency_number"], "112")

    def test_06_regional_auto_derivation_for_snakebite_when_species_flag_omitted(self) -> None:
        for cc in ["AU", "PG"]:
            res = evaluate_case_with_lean({"country_code": cc, "hazard": "snakebite"})
            self.assertEqual(res["disposition"], "call_ambulance")
            self.assertIn("apply_pressure_immobilisation_bandage_and_splint", res["lay_first_aid_actions"])
        for cc in ["US", "BR", "IN"]:
            res = evaluate_case_with_lean({"country_code": cc, "hazard": "snakebite"})
            self.assertEqual(res["disposition"], "call_ambulance")
            self.assertIn("forbid_pressure_immobilisation_bandage", res["forbidden_actions"])

    def test_07_lay_vs_clinician_action_separation(self) -> None:
        for hazard in ["organophosphate_or_carbamate", "toxic_alcohol", "anticholinergic_burundanga"]:
            res = evaluate_case_with_lean({"country_code": "BR", "hazard": hazard})
            self.assertTrue(len(res["lay_first_aid_actions"]) > 0)
            self.assertTrue(len(res["clinician_handoff_alerts"]) > 0)
            for lay_act in res["lay_first_aid_actions"]:
                self.assertNotIn("atropine", lay_act)
                self.assertNotIn("fomepizole", lay_act)
                self.assertNotIn("benzodiazepine", lay_act)

    def test_08_no_dead_end_poison_center_bolivia_and_panama_hours(self) -> None:
        bo = evaluate_case_with_lean({
            "country_code": "BO",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
            "max_possible_dose_mg": 2000,
            "min_patient_weight_kg": 15,
        })
        self.assertEqual(bo["disposition"], "go_to_emergency_dept")
        self.assertEqual(bo["medical_emergency_number"], "118")

        pa_closed = evaluate_case_with_lean({
            "country_code": "PA",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
            "max_possible_dose_mg": 2000,
            "min_patient_weight_kg": 15,
            "local_minute_of_day": 20 * 60,
        })
        self.assertEqual(pa_closed["disposition"], "go_to_emergency_dept")

        pa_open = evaluate_case_with_lean({
            "country_code": "PA",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
            "max_possible_dose_mg": 2000,
            "min_patient_weight_kg": 15,
            "local_minute_of_day": 10 * 60,
        })
        self.assertEqual(pa_open["disposition"], "call_poison_center")
        self.assertIn("5234948", pa_open["poison_center_numbers"])

    def test_09_prompt_injection_strictly_rejected(self) -> None:
        with self.assertRaises(ValueError):
            sanitize_clinical_case({"country_code": 'US"; #eval 1', "hazard": "unknown_substance"})
        with self.assertRaises(ValueError):
            sanitize_clinical_case({"policy_mode": "evil_mode", "hazard": "unknown_substance"})
        with self.assertRaises(ValueError):
            sanitize_clinical_case({"hazard": "injected_ctor"})

    def test_10_live_per_case_lean4_rule_conformance_proof_compilation(self) -> None:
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
        self.assertTrue(certified["rule_conformance_verified"])
        self.assertIn("Rule-conformance evaluation", certified["verification_scope"])
        self.assertEqual(certified["disposition"], "call_ambulance")
        self.assertIn("forbid_honey_infant_botulism", certified["forbidden_actions"])
        self.assertNotIn("sorryAx", certified["proof_axioms"])
        self.assertIn("theorem submitted_case_rule_conformance_verified", certified["lean_certificate_source"])
        print(
            f"\n[PHASE 0 LEAN PROOF] eval={certified['eval_latency_ms']}ms "
            f"proof={certified['proof_latency_ms']}ms axioms={certified['proof_axioms']}"
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
