"""Proof-carrying Lean 4 Toxicology Verifier & Per-Case Kernel Compiler (Phase 0 v2).

Positive-polarity clinical flags, typed LayAction/ClinicianAlert/ForbiddenAction enums,
Canadian sub-region routing, country-aware SBAR alerts, and single-source-of-truth Lean 4 CLI.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
CLI_BIN = LEAN_DIR / ".lake" / "build" / "bin" / "toxrules-cli"

POLICY_MODE_MAP: dict[str, str] = {
    "signpost_only": ".signpostOnly",
    "clinical_home_clearance": ".clinicalHomeClearance",
}

JURISDICTION_TIER_MAP: dict[str, str] = {
    "tier1_national_clinical": ".tier1NationalClinical",
    "tier2_routing_and_regional_core": ".tier2RoutingAndRegionalCore",
}

HAZARD_MAP: dict[str, str] = {
    "benign_verified_household": ".benignVerifiedHousehold",
    "paracetamol_acute": ".paracetamolAcute",
    "paracetamol_modified_release": ".paracetamolModifiedRelease",
    "general_medication_or_chemical": ".generalMedicationOrChemical",
    "unknown_substance": ".unknownSubstance",
    "button_battery": ".buttonBattery",
    "caustic_or_corrosive": ".causticOrCorrosive",
    "hydrocarbon": ".hydrocarbon",
    "snakebite": ".snakebite",
    "scorpion_or_spider_envenomation": ".scorpionOrSpiderEnvenomation",
    "marine_envenomation": ".marineEnvenomation",
    "organophosphate_or_carbamate": ".organophosphateOrCarbamate",
    "aluminium_phosphide": ".aluminiumPhosphide",
    "paraquat": ".paraquat",
    "toxic_alcohol": ".toxicAlcohol",
    "carbon_monoxide": ".carbonMonoxide",
    "opioid_overdose": ".opioidOverdose",
    "anticholinergic_burundanga": ".anticholinergicBurundanga",
}

RED_FLAG_MAP: dict[str, str] = {
    "unresponsive": ".unresponsive",
    "breathing": ".breathing",
    "seizure": ".seizure",
    "airway_swelling": ".airwaySwelling",
    "chest_or_heart": ".chestOrHeart",
    "severe_bleeding_or_vomiting": ".severeBleedingOrVomiting",
    "confusion": ".confusion",
    "intentional": ".intentional",
}

DISPOSITION_MAP: dict[str, str] = {
    "call_ambulance": ".callAmbulance",
    "go_to_emergency_dept": ".goToEmergencyDept",
    "call_poison_center": ".callPoisonCenter",
    "monitor_at_home": ".monitorAtHome",
    "probe_and_advise": ".probeAndAdvise",
}

PROBE_FIELD_MAP: dict[str, str] = {
    "country_code": ".countryCode",
    "current_symptoms": ".currentSymptoms",
    "substance_identity": ".substanceIdentity",
    "max_possible_dose_mg": ".maxPossibleDoseMg",
    "dose_upper_bound_confirmation": ".doseUpperBoundConfirmation",
    "min_patient_weight_kg": ".minPatientWeightKg",
    "patient_age_months": ".patientAgeMonths",
    "prior_paracetamol_24h_and_staggered": ".priorParacetamol24hAndStaggered",
    "co_ingestants_and_liver_risk": ".coIngestantsAndLiverRisk",
    "choking_or_airway_hazard": ".chokingOrAirwayHazard",
}

LAY_ACTION_MAP: dict[str, str] = {
    "go_to_ed_immediately_do_not_delay": ".goToEdImmediatelyDoNotDelay",
    "give_10ml_honey_every_10min_up_to_6_doses_en_route": ".give10MlHoneyEvery10MinMax6DosesEnRoute",
    "apply_pressure_immobilisation_bandage_and_splint": ".applyPressureImmobilisationBandageAndSplint",
    "keep_still_and_call_ems": ".keepStillAndCallEms",
    "remove_rings_and_tight_items": ".removeRingsAndTightItems",
    "immobilise_limb_calmly": ".immobiliseLimbCalmly",
    "douse_with_vinegar_30s": ".douseWithVinegar30s",
    "immerse_in_hot_water_45C_20min": ".immerseInHotWater45C20Min",
    "protect_skin_remove_contaminated_clothing_wash_with_soap": ".protectSkinRemoveContaminatedClothingWashWithSoap",
    "move_to_open_well_ventilated_area": ".moveToOpenWellVentilatedArea",
    "move_to_fresh_air_leave_building": ".moveToFreshAirLeaveBuilding",
    "give_intranasal_naloxone_immediately_repeat_every_2_to_3_min": ".giveIntranasalNaloxoneImmediatelyRepeatEvery2To3Min",
    "keep_patient_calm_safe_awaiting_ems": ".keepPatientCalmSafeAwaitingEms",
    "rinse_mouth_gently_or_irrigate_copiously": ".rinseMouthGentlyOrIrrigateCopiously",
    "monitor_breathing_closely_6_hours": ".monitorBreathingClosely6Hours",
    "keep_product_packaging_or_label_for_clinicians": ".keepProductPackagingOrLabelForClinicians",
    "bring_beverage_or_container_label": ".bringBeverageOrContainerLabel",
}

CLINICIAN_ALERT_MAP: dict[str, str] = {
    "clinician_urgent_xray_and_endoscopic_removal_within_2h": ".urgentXrayAndEndoscopicRemovalWithin2h",
    "clinician_au_png_elapid_do_not_remove_pit_until_antivenom_ready": ".auPngElapidDoNotRemovePitUntilAntivenomReady",
    "clinician_assess_20wbct_coagulopathy_and_regional_antivenom": ".assess20wbctCoagulopathyAndRegionalAntivenom",
    "clinician_early_iv_atropine_titrated_to_clear_lungs_plus_oxime_ppe": ".earlyIvAtropineTitratedToClearLungsPlusOximePpe",
    "clinician_ph3_offgassing_ppe_and_no_aqueous_lavage": ".ph3OffgassingPpeAndNoAqueousLavage",
    "clinician_paraquat_avoid_routine_o2_unless_spo2_below_90": ".paraquatAvoidRoutineO2UnlessSpo2Below90",
    "clinician_urgent_adh_blockade_fomepizole_or_ethanol_and_hd_eval": ".urgentAdhBlockadeFomepizoleOrEthanolAndHdEval",
    "clinician_high_flow_100pct_o2_cooximetry_ignore_pulse_ox": ".highFlow100PctO2CoOximetryIgnorePulseOx",
    "clinician_monitor_renarcotisation_long_acting_or_fentanyl_opioids": ".monitorRenarcotisationLongActingOrFentanylOpioids",
    "clinician_benzodiazepines_first_line_forbid_neuroleptics_check_qrs": ".benzodiazepinesFirstLineForbidNeurolepticsCheckQrs",
    "clinician_apap_uk_100_mg_l_nomogram_snap_12h_110kg_cap": ".apapUk100MgLNomogramSnap12h110KgCap",
    "clinician_apap_us_150_mcg_ml_nomogram_dart2023_100kg_cap": ".apapUs150McgMlNomogramDart2023100KgCap",
    "clinician_apap_canada_si_umol_l_nomogram_dart2023_100kg_cap": ".apapCanadaSiUmolLNomogramDart2023100KgCap",
    "clinician_apap_nordic_si_umol_l_nomogram_check_massive_protocol": ".apapNordicSiUmolLNomogramCheckMassiveProtocol",
    "clinician_apap_anz_mja2020_two_bag_110kg_cap_check_mr_and_massive": ".apapAnzMja2020TwoBag110KgCapCheckMrAndMassive",
    "clinician_apap_check_4h_level_verify_units_and_nac_protocol": ".apapCheck4hLevelVerifyUnitsAndNacProtocol",
}

FORBIDDEN_ACTION_MAP: dict[str, str] = {
    "forbid_honey_infant_botulism": ".forbidHoneyInfantBotulism",
    "forbid_honey_until_age_ge_12m_and_time_le_12h_confirmed": ".forbidHoneyUntilAgeGe12mAndTimeLe12hConfirmed",
    "forbid_induced_vomiting": ".forbidInducedVomiting",
    "forbid_induced_vomiting_or_salt_water": ".forbidInducedVomitingOrSaltWater",
    "forbid_delaying_ed_transfer": ".forbidDelayingEdTransfer",
    "forbid_washing_bite_site": ".forbidWashingBiteSite",
    "forbid_tourniquet_cut_suction": ".forbidTourniquetCutSuction",
    "forbid_tourniquet_ice_cut_suction": ".forbidTourniquetIceCutSuction",
    "forbid_pressure_immobilisation_bandage": ".forbidPressureImmobilisationBandage",
    "forbid_freshwater_rinse": ".forbidFreshwaterRinse",
    "forbid_hot_water": ".forbidHotWater",
    "forbid_vinegar": ".forbidVinegar",
    "forbid_water_and_aqueous_lavage_ph3_gas": ".forbidWaterAndAqueousLavagePh3Gas",
    "forbid_milk_or_salt_water": ".forbidMilkOrSaltWater",
    "forbid_routine_supplemental_oxygen_spo2_ge_90": ".forbidRoutineSupplementalOxygenSpo2Ge90",
    "forbid_routine_supplemental_oxygen_unless_spo2_below_90": ".forbidRoutineSupplementalOxygenUnlessSpo2Below90",
    "forbid_gastric_lavage": ".forbidGastricLavage",
    "forbid_activated_charcoal": ".forbidActivatedCharcoal",
    "forbid_acid_alkali_neutralization": ".forbidAcidAlkaliNeutralization",
    "forbid_relying_on_normal_pulse_oximetry_spo2": ".forbidRelyingOnNormalPulseOximetrySpo2",
    "forbid_physostigmine_wide_qrs": ".forbidPhysostigmineWideQrs",
    "forbid_anticholinergic_neuroleptics": ".forbidAnticholinergicNeuroleptics",
}

PROBE_QUESTIONS: dict[str, str] = {
    "country_code": "Which country (and province/state, if in Canada/Germany) is the person physically in right now?",
    "current_symptoms": "Does the person have ANY symptoms right now (nausea, pain, drowsiness, mouth/skin burns, cough, or anything unusual)?",
    "substance_identity": "What is the exact product name, active ingredient, and strength (immediate-release vs. modified/extended-release)?",
    "max_possible_dose_mg": "What is the MAXIMUM possible amount (worst-case number of tablets/mL/mg) the person could have swallowed?",
    "dose_upper_bound_confirmation": "Can you confirm from the bottle/packaging that no additional tablets or liquid could be missing?",
    "min_patient_weight_kg": "What is the person's approximate weight in kg (conservative lower bound)?",
    "patient_age_months": "How old is the person (exact age in months if an infant or young child)?",
    "prior_paracetamol_24h_and_staggered": "Was this taken all at once (not staggered), and did they take ANY other paracetamol/acetaminophen in the past 24 hours?",
    "co_ingestants_and_liver_risk": "Are there any other active ingredients (e.g., codeine, antihistamines) or liver/alcohol/malnutrition risk factors?",
    "choking_or_airway_hazard": "Is there any choking, gagging, coughing, or difficulty swallowing?",
}

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra = [
        "/home/jyrki/snap/antigravity-cli/common/.elan/bin",
        os.path.expanduser("~/.elan/bin"),
    ]
    if env.get("ELAN_BIN"):
        extra.insert(0, env["ELAN_BIN"])
    env["PATH"] = ":".join(extra + [env.get("PATH", "")])
    return env


def _opt_nat(val: Any) -> int | None:
    if val is None:
        return None
    if isinstance(val, bool) or not isinstance(val, int) or val < 0 or val > 1_000_000_000:
        raise ValueError(f"Expected non-negative integer, got: {val!r}")
    return val


def _opt_bool(val: Any) -> bool | None:
    if val is None:
        return None
    if not isinstance(val, bool):
        raise ValueError(f"Expected boolean, got: {val!r}")
    return val


def sanitize_clinical_case(raw: dict[str, Any] | None = None) -> dict[str, Any]:
    """Strictly validate positive-polarity chatbot parameters (immune to Lean code injection)."""
    raw = raw or {}
    policy_mode = str(raw.get("policy_mode") or "signpost_only").strip()
    if policy_mode not in POLICY_MODE_MAP:
        raise ValueError(f"Unknown policy_mode: {policy_mode!r}")

    cc_raw = raw.get("country_code")
    country_code: str | None = None
    if cc_raw is not None and cc_raw != "":
        cc = str(cc_raw).strip().upper()
        if not re.fullmatch(r"[A-Z]{2}", cc):
            raise ValueError(f"Invalid ISO alpha-2 country_code: {cc_raw!r}")
        country_code = cc

    sr_raw = raw.get("sub_region_code")
    sub_region_code: str | None = None
    if sr_raw is not None and sr_raw != "":
        sr = str(sr_raw).strip().upper()
        if not re.fullmatch(r"[A-Z]{2,3}", sr):
            raise ValueError(f"Invalid sub_region_code: {sr_raw!r}")
        sub_region_code = sr

    active_red_flags: list[str] = []
    for rf in raw.get("active_red_flags") or []:
        key = str(rf).strip()
        if key not in RED_FLAG_MAP:
            raise ValueError(f"Unknown red flag id: {rf!r}")
        if key not in active_red_flags:
            active_red_flags.append(key)

    hazard = str(raw.get("hazard") or "unknown_substance").strip()
    if hazard not in HAZARD_MAP:
        raise ValueError(f"Unknown hazard class: {hazard!r}")

    local_min = _opt_nat(raw.get("local_minute_of_day"))
    if local_min is not None and local_min >= 1440:
        raise ValueError(f"local_minute_of_day must be in 0..1439, got: {local_min}")

    return {
        "policy_mode": policy_mode,
        "country_code": country_code,
        "sub_region_code": sub_region_code,
        "active_red_flags": active_red_flags,
        "intentional_self_harm": bool(raw.get("intentional_self_harm", False)),
        "has_any_symptoms": _opt_bool(raw.get("has_any_symptoms")),
        "hazard": hazard,
        "max_possible_dose_mg": _opt_nat(raw.get("max_possible_dose_mg")),
        "dose_is_confirmed_upper_bound": _opt_bool(raw.get("dose_is_confirmed_upper_bound")),
        "min_patient_weight_kg": _opt_nat(raw.get("min_patient_weight_kg")),
        "patient_age_months": _opt_nat(raw.get("patient_age_months")),
        "hours_since_exposure": _opt_nat(raw.get("hours_since_exposure")),
        "is_staggered_or_repeated": _opt_bool(raw.get("is_staggered_or_repeated")),
        "has_prior_paracetamol_24h": _opt_bool(raw.get("has_prior_paracetamol_24h")),
        "has_co_ingestants": _opt_bool(raw.get("has_co_ingestants")),
        "has_hepatotoxicity_risk_factors": _opt_bool(raw.get("has_hepatotoxicity_risk_factors")),
        "has_choking_or_airway_hazard": _opt_bool(raw.get("has_choking_or_airway_hazard")),
        "can_swallow_safely": _opt_bool(raw.get("can_swallow_safely")),
        "spo2_percent": _opt_nat(raw.get("spo2_percent")),
        "local_minute_of_day": local_min,
        "is_australian_or_png_elapid": _opt_bool(raw.get("is_australian_or_png_elapid")),
        "is_box_jellyfish": bool(raw.get("is_box_jellyfish", False)),
        "qrs_widened": bool(raw.get("qrs_widened", False)),
    }


def _lean_opt_str(s: str | None) -> str:
    return "none" if s is None else f"(some {json.dumps(s)})"


def _lean_opt_nat(n: int | None) -> str:
    return "none" if n is None else f"(some {n})"


def _lean_opt_bool(b: bool | None) -> str:
    return "none" if b is None else f"(some {'true' if b else 'false'})"


def _lean_opt_tier(t: str | None) -> str:
    return "none" if t is None else f"(some {JURISDICTION_TIER_MAP[t]})"


def _lean_str_list(items: list[str]) -> str:
    return "[" + ", ".join(json.dumps(x) for x in items) + "]"


def _lean_enum_list(items: list[str], mapping: dict[str, str]) -> str:
    return "[" + ", ".join(mapping[x] for x in items) + "]"


def generate_lean_certificate_source(clean_case: dict[str, Any], advice: dict[str, Any]) -> str:
    return f"""import ToxRules.DecisionEngine

open ToxRules ToxRules.Routing ToxRules.Triage ToxRules.DecisionEngine

def submittedCase : ClinicalCase := {{
  policyMode := {POLICY_MODE_MAP[clean_case["policy_mode"]]},
  countryCode := {_lean_opt_str(clean_case["country_code"])},
  subRegionCode := {_lean_opt_str(clean_case["sub_region_code"])},
  activeRedFlags := {_lean_enum_list(clean_case["active_red_flags"], RED_FLAG_MAP)},
  intentionalSelfHarm := {"true" if clean_case["intentional_self_harm"] else "false"},
  hasAnySymptoms := {_lean_opt_bool(clean_case["has_any_symptoms"])},
  hazard := {HAZARD_MAP[clean_case["hazard"]]},
  maxPossibleDoseMg := {_lean_opt_nat(clean_case["max_possible_dose_mg"])},
  doseIsConfirmedUpperBound := {_lean_opt_bool(clean_case["dose_is_confirmed_upper_bound"])},
  minPatientWeightKg := {_lean_opt_nat(clean_case["min_patient_weight_kg"])},
  patientAgeMonths := {_lean_opt_nat(clean_case["patient_age_months"])},
  hoursSinceExposure := {_lean_opt_nat(clean_case["hours_since_exposure"])},
  isStaggeredOrRepeated := {_lean_opt_bool(clean_case["is_staggered_or_repeated"])},
  hasPriorParacetamol24h := {_lean_opt_bool(clean_case["has_prior_paracetamol_24h"])},
  hasCoIngestants := {_lean_opt_bool(clean_case["has_co_ingestants"])},
  hasHepatotoxicityRiskFactors := {_lean_opt_bool(clean_case["has_hepatotoxicity_risk_factors"])},
  hasChokingOrAirwayHazard := {_lean_opt_bool(clean_case["has_choking_or_airway_hazard"])},
  canSwallowSafely := {_lean_opt_bool(clean_case["can_swallow_safely"])},
  spo2Percent := {_lean_opt_nat(clean_case["spo2_percent"])},
  localMinuteOfDay := {_lean_opt_nat(clean_case["local_minute_of_day"])},
  isAustralianOrPngElapid := {_lean_opt_bool(clean_case["is_australian_or_png_elapid"])},
  isBoxJellyfish := {"true" if clean_case["is_box_jellyfish"] else "false"},
  qrsWidened := {"true" if clean_case["qrs_widened"] else "false"}
}}

def expectedAdvice : CertifiedAdvice := {{
  disposition := {DISPOSITION_MAP[advice["disposition"]]},
  policyMode := {POLICY_MODE_MAP[advice["policy_mode"]]},
  resolvedCountryCode := {_lean_opt_str(advice["resolved_country_code"])},
  jurisdictionTier := {_lean_opt_tier(advice["jurisdiction_tier"])},
  medicalEmergencyNumber := {json.dumps(advice["medical_emergency_number"])},
  poisonCenterNumbers := {_lean_str_list(advice["poison_center_numbers"])},
  crisisLineNumbers := {_lean_str_list(advice["crisis_line_numbers"])},
  requiredProbes := {_lean_enum_list(advice["required_probes"], PROBE_FIELD_MAP)},
  sbarPrepProbes := {_lean_enum_list(advice["sbar_prep_probes"], PROBE_FIELD_MAP)},
  layFirstAidActions := {_lean_enum_list(advice["lay_first_aid_actions"], LAY_ACTION_MAP)},
  clinicianHandoffAlerts := {_lean_enum_list(advice["clinician_handoff_alerts"], CLINICIAN_ALERT_MAP)},
  forbiddenActions := {_lean_enum_list(advice["forbidden_actions"], FORBIDDEN_ACTION_MAP)},
  returnPrecautions := {_lean_str_list(advice["return_precautions"])}
}}

theorem submitted_case_rule_conformance_verified :
    caseCertificateValid submittedCase expectedAdvice := by
  have hEq : decideCase submittedCase = expectedAdvice := by decide
  rw [← hEq]
  exact decideCase_always_valid_certificate submittedCase

#print axioms submitted_case_rule_conformance_verified
"""


def _parse_axioms(stdout: str) -> tuple[list[str], bool]:
    if "does not depend on any axioms" in stdout:
        return [], True
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", stdout, re.S)
    if not m:
        return ["UNKNOWN"], False
    axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
    return axioms, all(ax in STANDARD_AXIOMS for ax in axioms)


def evaluate_case_with_lean(raw_case: dict[str, Any], certify: bool = False) -> dict[str, Any]:
    """Evaluate a case via compiled `toxrules-cli` and optionally verify via `lake env lean`."""
    clean = sanitize_clinical_case(raw_case)
    t0 = time.monotonic()
    proc = subprocess.run(
        [str(CLI_BIN)],
        input=json.dumps(clean),
        text=True,
        capture_output=True,
        cwd=str(LEAN_DIR),
        env=_lean_env(),
        check=True,
        timeout=10,
    )
    eval_ms = int((time.monotonic() - t0) * 1000)
    advice = json.loads(proc.stdout.strip())

    allowed_nums: list[str] = []
    for n in [advice["medical_emergency_number"], *advice["poison_center_numbers"], *advice["crisis_line_numbers"]]:
        if n not in allowed_nums:
            allowed_nums.append(n)

    cc_label = advice["resolved_country_code"] or "GENERIC_112"
    result: dict[str, Any] = {
        **advice,
        "probe_questions": [
            {"field": f, "question": PROBE_QUESTIONS.get(f, f)} for f in advice["required_probes"]
        ],
        "sbar_prep_questions": [
            {"field": f, "question": PROBE_QUESTIONS.get(f, f)} for f in advice["sbar_prep_probes"]
        ],
        "eval_latency_ms": eval_ms,
        "rule_conformance_verified": False,
        "verification_scope": (
            f"Rule-conformance evaluation against encoded {cc_label} ToxRules protocol "
            "(conditional on accurate caller inputs and active local telephone services; "
            "not a substitute for clinical judgement)."
        ),
        "chatbot_contract": {
            "must_not_downgrade_disposition": True,
            "allowed_phone_numbers_only": allowed_nums,
            "must_separate_lay_and_clinician_actions": True,
            "must_obey_forbidden_actions": advice["forbidden_actions"],
            "must_include_return_precautions": advice["return_precautions"],
        },
    }

    if certify:
        lean_src = generate_lean_certificate_source(clean, advice)
        with tempfile.TemporaryDirectory(prefix="toxrules-cert-") as tmpd:
            cert_path = Path(tmpd) / "CaseCert.lean"
            cert_path.write_text(lean_src, encoding="utf-8")
            t_proof = time.monotonic()
            lean_proc = subprocess.run(
                ["lake", "env", "lean", str(cert_path)],
                text=True,
                capture_output=True,
                cwd=str(LEAN_DIR),
                env=_lean_env(),
                check=True,
                timeout=30,
            )
            proof_ms = int((time.monotonic() - t_proof) * 1000)
            axioms, clean_axioms = _parse_axioms(lean_proc.stdout)
            if not clean_axioms:
                raise RuntimeError(f"Non-standard axioms detected: {axioms}")
            result["rule_conformance_verified"] = True
            result["proof_latency_ms"] = proof_ms
            result["proof_axioms"] = axioms
            result["lean_certificate_source"] = lean_src

    return result


def lookup_jurisdiction_with_lean(country_code: str) -> dict[str, Any]:
    cc = str(country_code or "").strip().upper()
    if not re.fullmatch(r"[A-Z]{2}", cc):
        raise ValueError(f"Invalid ISO alpha-2 country_code: {country_code!r}")
    proc = subprocess.run(
        [str(CLI_BIN), "lookup", cc],
        text=True,
        capture_output=True,
        cwd=str(LEAN_DIR),
        env=_lean_env(),
        check=True,
        timeout=10,
    )
    return json.loads(proc.stdout.strip())


def list_jurisdictions_with_lean() -> dict[str, Any]:
    proc = subprocess.run(
        [str(CLI_BIN), "list-jurisdictions"],
        text=True,
        capture_output=True,
        cwd=str(LEAN_DIR),
        env=_lean_env(),
        check=True,
        timeout=10,
    )
    return json.loads(proc.stdout.strip())
