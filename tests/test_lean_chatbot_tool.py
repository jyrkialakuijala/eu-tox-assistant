"""Unit tests for the Phase 0 v2 Lean 4 DecisionEngine (positive polarity, typed actions, sub-region routing)."""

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
        "is_staggered_or_repeated": False,
        "has_prior_paracetamol_24h": False,
        "has_co_ingestants": False,
        "has_hepatotoxicity_risk_factors": False,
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

    def test_02_signpost_only_immediately_signposts_with_nonblocking_sbar_prep(self) -> None:
        # Once country & symptom status are known, signpost_only emits call_poison_center IMMEDIATELY
        # (never blocks behind probe_and_advise for dose/weight!) and puts dose/weight in sbar_prep_probes!
        res = evaluate_case_with_lean({
            "country_code": "FI",
            "hazard": "paracetamol_acute",
            "has_any_symptoms": False,
        })
        self.assertEqual(res["policy_mode"], "signpost_only")
        self.assertEqual(res["disposition"], "call_poison_center")
        self.assertEqual(res["required_probes"], [])
        self.assertIn("max_possible_dose_mg", res["sbar_prep_probes"])
        self.assertIn("min_patient_weight_kg", res["sbar_prep_probes"])
        self.assertIn("0800147111", res["poison_center_numbers"])

        # Even with every safe exclusion passed, signpost_only NEVER emits monitor_at_home
        locked = evaluate_case_with_lean(_full_safe_paracetamol_case(policy_mode="signpost_only"))
        self.assertEqual(locked["disposition"], "call_poison_center")

    def test_03_positive_polarity_home_clearance_gates_block_every_single_exclusion(self) -> None:
        ok = evaluate_case_with_lean(_full_safe_paracetamol_case())
        self.assertEqual(ok["disposition"], "monitor_at_home")

        blocking_mutations = [
            ("staggered_ingestion", {"is_staggered_or_repeated": True}),
            ("prior_24h_paracetamol", {"has_prior_paracetamol_24h": True}),
            ("co_ingestants", {"has_co_ingestants": True}),
            ("hepatotoxicity_risk_factors", {"has_hepatotoxicity_risk_factors": True}),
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

    def test_04_benign_household_positive_polarity_choking_gate(self) -> None:
        safe = evaluate_case_with_lean({
            "policy_mode": "clinical_home_clearance",
            "country_code": "SE",
            "hazard": "benign_verified_household",
            "has_any_symptoms": False,
            "has_choking_or_airway_hazard": False,
        })
        self.assertEqual(safe["disposition"], "monitor_at_home")

        unknown = evaluate_case_with_lean({
            "policy_mode": "clinical_home_clearance",
            "country_code": "SE",
            "hazard": "benign_verified_household",
            "has_any_symptoms": False,
            "has_choking_or_airway_hazard": None,
        })
        self.assertEqual(unknown["disposition"], "probe_and_advise")
        self.assertIn("choking_or_airway_hazard", unknown["required_probes"])

        choking = evaluate_case_with_lean({
            "policy_mode": "clinical_home_clearance",
            "country_code": "SE",
            "hazard": "benign_verified_household",
            "has_any_symptoms": False,
            "has_choking_or_airway_hazard": True,
        })
        self.assertEqual(choking["disposition"], "call_poison_center")

    def test_05_canadian_subregion_routing_and_country_specific_sbar_alerts(self) -> None:
        qc = evaluate_case_with_lean({
            "country_code": "CA",
            "sub_region_code": "QC",
            "has_any_symptoms": False,
            "hazard": "paracetamol_acute",
        })
        self.assertEqual(qc["poison_center_numbers"], ["18004635060"])
        self.assertIn("clinician_apap_canada_si_umol_l_nomogram_dart2023_100kg_cap", qc["clinician_handoff_alerts"])

        nu = evaluate_case_with_lean({
            "country_code": "CA",
            "sub_region_code": "NU",
            "has_any_symptoms": False,
            "hazard": "paracetamol_acute",
        })
        self.assertEqual(nu["disposition"], "go_to_emergency_dept")
        self.assertEqual(nu["poison_center_numbers"], [])

        on = evaluate_case_with_lean({
            "country_code": "CA",
            "sub_region_code": "ON",
            "has_any_symptoms": False,
            "hazard": "paracetamol_acute",
        })
        self.assertEqual(on["poison_center_numbers"], ["18447647669"])

        gb = evaluate_case_with_lean({"country_code": "GB", "has_any_symptoms": False, "hazard": "paracetamol_acute"})
        self.assertIn("clinician_apap_uk_100_mg_l_nomogram_snap_12h_110kg_cap", gb["clinician_handoff_alerts"])

        us = evaluate_case_with_lean({"country_code": "US", "has_any_symptoms": False, "hazard": "paracetamol_acute"})
        self.assertIn("clinician_apap_us_150_mcg_ml_nomogram_dart2023_100kg_cap", us["clinician_handoff_alerts"])

    def test_06_regional_auto_derivation_for_snakebite_when_species_flag_omitted(self) -> None:
        for cc in ["AU", "PG"]:
            res = evaluate_case_with_lean({"country_code": cc, "hazard": "snakebite"})
            self.assertEqual(res["disposition"], "call_ambulance")
            self.assertIn("apply_pressure_immobilisation_bandage_and_splint", res["lay_first_aid_actions"])
        for cc in ["US", "BR", "IN"]:
            res = evaluate_case_with_lean({"country_code": cc, "hazard": "snakebite"})
            self.assertEqual(res["disposition"], "call_ambulance")
            self.assertIn("forbid_pressure_immobilisation_bandage", res["forbidden_actions"])

    def test_07_no_dead_end_poison_center_bolivia_and_panama_hours(self) -> None:
        bo = evaluate_case_with_lean({"country_code": "BO", "hazard": "paracetamol_acute", "has_any_symptoms": False})
        self.assertEqual(bo["disposition"], "go_to_emergency_dept")
        self.assertEqual(bo["medical_emergency_number"], "118")

        pa_closed = evaluate_case_with_lean({
            "country_code": "PA", "hazard": "paracetamol_acute", "has_any_symptoms": False, "local_minute_of_day": 20 * 60,
        })
        self.assertEqual(pa_closed["disposition"], "go_to_emergency_dept")

        pa_open = evaluate_case_with_lean({
            "country_code": "PA", "hazard": "paracetamol_acute", "has_any_symptoms": False, "local_minute_of_day": 10 * 60,
        })
        self.assertEqual(pa_open["disposition"], "call_poison_center")
        self.assertIn("5234948", pa_open["poison_center_numbers"])

    def test_08_prompt_injection_strictly_rejected(self) -> None:
        with self.assertRaises(ValueError):
            sanitize_clinical_case({"country_code": 'US"; #eval 1', "hazard": "unknown_substance"})
        with self.assertRaises(ValueError):
            sanitize_clinical_case({"sub_region_code": 'QC"; #eval 1', "hazard": "unknown_substance"})
        with self.assertRaises(ValueError):
            sanitize_clinical_case({"policy_mode": "evil_mode", "hazard": "unknown_substance"})

    def test_09_live_per_case_lean4_rule_conformance_proof_with_full_allowlist_invariant(self) -> None:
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
            f"\n[PHASE 0 v2 LEAN PROOF] eval={certified['eval_latency_ms']}ms "
            f"proof={certified['proof_latency_ms']}ms axioms={certified['proof_axioms']}"
        )

    def test_10_german_bundesland_subregion_routing_and_verification_metadata(self) -> None:
        expected = {
            "SL": ["0613119240"],  # Saarland -> Mainz (closed Homburg excluded)
            "BY": ["08919240"],    # Bavaria -> Munich
            "BE": ["03019240"],    # Berlin -> Charite Berlin
            "HH": ["055119240"],   # Hamburg -> Goettingen GIZ-Nord
        }
        for state, numbers in expected.items():
            with self.subTest(german_state=state):
                res = evaluate_case_with_lean({
                    "country_code": "DE",
                    "sub_region_code": state,
                    "has_any_symptoms": False,
                    "hazard": "paracetamol_acute",
                })
                self.assertEqual(res["disposition"], "call_poison_center")
                self.assertEqual(res["poison_center_numbers"], numbers)
                self.assertNotIn("0684119240", res["poison_center_numbers"])
                self.assertEqual(res["clinical_validation_status"], "research_prototype_unvalidated")
                self.assertEqual(res["directory_last_verified_date"], "2026-12-16")

        de_dir = lookup_jurisdiction_with_lean("DE")
        self.assertEqual(de_dir["last_verified_date"], "2026-12-16")
        self.assertEqual(de_dir["clinical_validation_status"], "research_prototype_unvalidated")


if __name__ == "__main__":
    unittest.main(verbosity=2)
