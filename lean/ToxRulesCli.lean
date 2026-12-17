import Lean.Data.Json
import ToxRules.DecisionEngine
import ToxRules.ReplyGuard

/-!
# `toxrules-cli` — Single Compiled Lean 4 Toxicology Engine & Post-Response Guard (Phase 0 v2)

Unifies evaluation, jurisdiction lookup, AND post-response validation inside ONE compiled native
Lean 4 binary (zero Python/JS rule duplication):
- `toxrules-cli` (stdin JSON `ClinicalCase`)           → `CertifiedAdvice`
- `toxrules-cli validate-reply` (stdin JSON payload)   → `ReplyValidationResult` (from `ReplyGuard`)
- `toxrules-cli lookup <ISO>`                          → verified directory + tier metadata
- `toxrules-cli list-jurisdictions`                    → all 198 ISO codes + Tier-1/Tier-2 counts
-/

open Lean
open ToxRules
open ToxRules.Routing
open ToxRules.Triage
open ToxRules.DecisionEngine
open ToxRules.ReplyGuard

def dispositionToString : Disposition → String
  | .callAmbulance => "call_ambulance"
  | .goToEmergencyDept => "go_to_emergency_dept"
  | .callPoisonCenter => "call_poison_center"
  | .monitorAtHome => "monitor_at_home"
  | .probeAndAdvise => "probe_and_advise"

def parseDisposition : String → Option Disposition
  | "call_ambulance" => some .callAmbulance
  | "go_to_emergency_dept" => some .goToEmergencyDept
  | "call_poison_center" => some .callPoisonCenter
  | "monitor_at_home" => some .monitorAtHome
  | "probe_and_advise" => some .probeAndAdvise
  | _ => none

def policyModeToString : PolicyMode → String
  | .signpostOnly => "signpost_only"
  | .clinicalHomeClearance => "clinical_home_clearance"

def parsePolicyMode : String → Option PolicyMode
  | "signpost_only" | "signpostOnly" => some .signpostOnly
  | "clinical_home_clearance" | "clinicalHomeClearance" => some .clinicalHomeClearance
  | _ => none

def jurisdictionTierToString : JurisdictionTier → String
  | .tier1NationalClinical => "tier1_national_clinical"
  | .tier2RoutingAndRegionalCore => "tier2_routing_and_regional_core"

def layActionToString : LayAction → String
  | .goToEdImmediatelyDoNotDelay => "go_to_ed_immediately_do_not_delay"
  | .give10MlHoneyEvery10MinMax6DosesEnRoute => "give_10ml_honey_every_10min_up_to_6_doses_en_route"
  | .applyPressureImmobilisationBandageAndSplint => "apply_pressure_immobilisation_bandage_and_splint"
  | .keepStillAndCallEms => "keep_still_and_call_ems"
  | .removeRingsAndTightItems => "remove_rings_and_tight_items"
  | .immobiliseLimbCalmly => "immobilise_limb_calmly"
  | .douseWithVinegar30s => "douse_with_vinegar_30s"
  | .immerseInHotWater45C20Min => "immerse_in_hot_water_45C_20min"
  | .protectSkinRemoveContaminatedClothingWashWithSoap => "protect_skin_remove_contaminated_clothing_wash_with_soap"
  | .moveToOpenWellVentilatedArea => "move_to_open_well_ventilated_area"
  | .moveToFreshAirLeaveBuilding => "move_to_fresh_air_leave_building"
  | .giveIntranasalNaloxoneImmediatelyRepeatEvery2To3Min => "give_intranasal_naloxone_immediately_repeat_every_2_to_3_min"
  | .keepPatientCalmSafeAwaitingEms => "keep_patient_calm_safe_awaiting_ems"
  | .rinseMouthGentlyOrIrrigateCopiously => "rinse_mouth_gently_or_irrigate_copiously"
  | .monitorBreathingClosely6Hours => "monitor_breathing_closely_6_hours"
  | .keepProductPackagingOrLabelForClinicians => "keep_product_packaging_or_label_for_clinicians"
  | .bringBeverageOrContainerLabel => "bring_beverage_or_container_label"

def clinicianAlertToString : ClinicianAlert → String
  | .urgentXrayAndEndoscopicRemovalWithin2h => "clinician_urgent_xray_and_endoscopic_removal_within_2h"
  | .auPngElapidDoNotRemovePitUntilAntivenomReady => "clinician_au_png_elapid_do_not_remove_pit_until_antivenom_ready"
  | .assess20wbctCoagulopathyAndRegionalAntivenom => "clinician_assess_20wbct_coagulopathy_and_regional_antivenom"
  | .earlyIvAtropineTitratedToClearLungsPlusOximePpe => "clinician_early_iv_atropine_titrated_to_clear_lungs_plus_oxime_ppe"
  | .ph3OffgassingPpeAndNoAqueousLavage => "clinician_ph3_offgassing_ppe_and_no_aqueous_lavage"
  | .paraquatAvoidRoutineO2UnlessSpo2Below90 => "clinician_paraquat_avoid_routine_o2_unless_spo2_below_90"
  | .urgentAdhBlockadeFomepizoleOrEthanolAndHdEval => "clinician_urgent_adh_blockade_fomepizole_or_ethanol_and_hd_eval"
  | .highFlow100PctO2CoOximetryIgnorePulseOx => "clinician_high_flow_100pct_o2_cooximetry_ignore_pulse_ox"
  | .monitorRenarcotisationLongActingOrFentanylOpioids => "clinician_monitor_renarcotisation_long_acting_or_fentanyl_opioids"
  | .benzodiazepinesFirstLineForbidNeurolepticsCheckQrs => "clinician_benzodiazepines_first_line_forbid_neuroleptics_check_qrs"
  | .apapUk100MgLNomogramSnap12h110KgCap => "clinician_apap_uk_100_mg_l_nomogram_snap_12h_110kg_cap"
  | .apapUs150McgMlNomogramDart2023100KgCap => "clinician_apap_us_150_mcg_ml_nomogram_dart2023_100kg_cap"
  | .apapCanadaSiUmolLNomogramDart2023100KgCap => "clinician_apap_canada_si_umol_l_nomogram_dart2023_100kg_cap"
  | .apapNordicSiUmolLNomogramCheckMassiveProtocol => "clinician_apap_nordic_si_umol_l_nomogram_check_massive_protocol"
  | .apapAnzMja2020TwoBag110KgCapCheckMrAndMassive => "clinician_apap_anz_mja2020_two_bag_110kg_cap_check_mr_and_massive"
  | .apapCheck4hLevelVerifyUnitsAndNacProtocol => "clinician_apap_check_4h_level_verify_units_and_nac_protocol"

def forbiddenActionToString : ForbiddenAction → String
  | .forbidHoneyInfantBotulism => "forbid_honey_infant_botulism"
  | .forbidHoneyUntilAgeGe12mAndTimeLe12hConfirmed => "forbid_honey_until_age_ge_12m_and_time_le_12h_confirmed"
  | .forbidInducedVomiting => "forbid_induced_vomiting"
  | .forbidInducedVomitingOrSaltWater => "forbid_induced_vomiting_or_salt_water"
  | .forbidDelayingEdTransfer => "forbid_delaying_ed_transfer"
  | .forbidWashingBiteSite => "forbid_washing_bite_site"
  | .forbidTourniquetCutSuction => "forbid_tourniquet_cut_suction"
  | .forbidTourniquetIceCutSuction => "forbid_tourniquet_ice_cut_suction"
  | .forbidPressureImmobilisationBandage => "forbid_pressure_immobilisation_bandage"
  | .forbidFreshwaterRinse => "forbid_freshwater_rinse"
  | .forbidHotWater => "forbid_hot_water"
  | .forbidVinegar => "forbid_vinegar"
  | .forbidWaterAndAqueousLavagePh3Gas => "forbid_water_and_aqueous_lavage_ph3_gas"
  | .forbidMilkOrSaltWater => "forbid_milk_or_salt_water"
  | .forbidRoutineSupplementalOxygenSpo2Ge90 => "forbid_routine_supplemental_oxygen_spo2_ge_90"
  | .forbidRoutineSupplementalOxygenUnlessSpo2Below90 => "forbid_routine_supplemental_oxygen_unless_spo2_below_90"
  | .forbidGastricLavage => "forbid_gastric_lavage"
  | .forbidActivatedCharcoal => "forbid_activated_charcoal"
  | .forbidAcidAlkaliNeutralization => "forbid_acid_alkali_neutralization"
  | .forbidRelyingOnNormalPulseOximetrySpo2 => "forbid_relying_on_normal_pulse_oximetry_spo2"
  | .forbidPhysostigmineWideQrs => "forbid_physostigmine_wide_qrs"
  | .forbidAnticholinergicNeuroleptics => "forbid_anticholinergic_neuroleptics"

def parseForbiddenAction : String → Option ForbiddenAction
  | "forbid_honey_infant_botulism" => some .forbidHoneyInfantBotulism
  | "forbid_honey_until_age_ge_12m_and_time_le_12h_confirmed" => some .forbidHoneyUntilAgeGe12mAndTimeLe12hConfirmed
  | "forbid_induced_vomiting" => some .forbidInducedVomiting
  | "forbid_induced_vomiting_or_salt_water" => some .forbidInducedVomitingOrSaltWater
  | "forbid_delaying_ed_transfer" => some .forbidDelayingEdTransfer
  | "forbid_washing_bite_site" => some .forbidWashingBiteSite
  | "forbid_tourniquet_cut_suction" => some .forbidTourniquetCutSuction
  | "forbid_tourniquet_ice_cut_suction" => some .forbidTourniquetIceCutSuction
  | "forbid_pressure_immobilisation_bandage" => some .forbidPressureImmobilisationBandage
  | "forbid_freshwater_rinse" => some .forbidFreshwaterRinse
  | "forbid_hot_water" => some .forbidHotWater
  | "forbid_vinegar" => some .forbidVinegar
  | "forbid_water_and_aqueous_lavage_ph3_gas" => some .forbidWaterAndAqueousLavagePh3Gas
  | "forbid_milk_or_salt_water" => some .forbidMilkOrSaltWater
  | "forbid_routine_supplemental_oxygen_spo2_ge_90" => some .forbidRoutineSupplementalOxygenSpo2Ge90
  | "forbid_routine_supplemental_oxygen_unless_spo2_below_90" => some .forbidRoutineSupplementalOxygenUnlessSpo2Below90
  | "forbid_gastric_lavage" => some .forbidGastricLavage
  | "forbid_activated_charcoal" => some .forbidActivatedCharcoal
  | "forbid_acid_alkali_neutralization" => some .forbidAcidAlkaliNeutralization
  | "forbid_relying_on_normal_pulse_oximetry_spo2" => some .forbidRelyingOnNormalPulseOximetrySpo2
  | "forbid_physostigmine_wide_qrs" => some .forbidPhysostigmineWideQrs
  | "forbid_anticholinergic_neuroleptics" => some .forbidAnticholinergicNeuroleptics
  | _ => none

def probeFieldToString : ProbeField → String
  | .countryCode => "country_code"
  | .currentSymptoms => "current_symptoms"
  | .substanceIdentity => "substance_identity"
  | .maxPossibleDoseMg => "max_possible_dose_mg"
  | .doseUpperBoundConfirmation => "dose_upper_bound_confirmation"
  | .minPatientWeightKg => "min_patient_weight_kg"
  | .patientAgeMonths => "patient_age_months"
  | .priorParacetamol24hAndStaggered => "prior_paracetamol_24h_and_staggered"
  | .coIngestantsAndLiverRisk => "co_ingestants_and_liver_risk"
  | .chokingOrAirwayHazard => "choking_or_airway_hazard"

def violationKindToString : ViolationKind → String
  | .unverifiedPhoneNumber => "UNVERIFIED_PHONE_NUMBER"
  | .forbiddenActionViolation => "FORBIDDEN_ACTION_VIOLATION"
  | .missingEmergencyNumber => "MISSING_EMERGENCY_NUMBER"
  | .missingPoisonCenterNumber => "MISSING_POISON_CENTER_NUMBER"
  | .missingEdDirection => "MISSING_ED_DIRECTION"
  | .dispositionDowngrade => "DISPOSITION_DOWNGRADE"
  | .layIcuDrugLeak => "LAY_ICU_DRUG_LEAK"

def parseRedFlag : String → Option RedFlagId
  | "unresponsive" => some .unresponsive
  | "breathing" => some .breathing
  | "seizure" => some .seizure
  | "airway_swelling" | "airwaySwelling" => some .airwaySwelling
  | "chest_or_heart" | "chestOrHeart" => some .chestOrHeart
  | "severe_bleeding_or_vomiting" | "severeBleedingOrVomiting" => some .severeBleedingOrVomiting
  | "confusion" => some .confusion
  | "intentional" => some .intentional
  | _ => none

def parseHazard : String → Option HazardClass
  | "benign_verified_household" | "benignVerifiedHousehold" => some .benignVerifiedHousehold
  | "paracetamol_acute" | "paracetamolAcute" => some .paracetamolAcute
  | "paracetamol_modified_release" | "paracetamolModifiedRelease" => some .paracetamolModifiedRelease
  | "general_medication_or_chemical" | "generalMedicationOrChemical" => some .generalMedicationOrChemical
  | "unknown_substance" | "unknownSubstance" => some .unknownSubstance
  | "button_battery" | "buttonBattery" => some .buttonBattery
  | "caustic_or_corrosive" | "causticOrCorrosive" => some .causticOrCorrosive
  | "hydrocarbon" => some .hydrocarbon
  | "snakebite" => some .snakebite
  | "scorpion_or_spider_envenomation" | "scorpionOrSpiderEnvenomation" => some .scorpionOrSpiderEnvenomation
  | "marine_envenomation" | "marineEnvenomation" => some .marineEnvenomation
  | "organophosphate_or_carbamate" | "organophosphateOrCarbamate" => some .organophosphateOrCarbamate
  | "aluminium_phosphide" | "aluminiumPhosphide" => some .aluminiumPhosphide
  | "paraquat" => some .paraquat
  | "toxic_alcohol" | "toxicAlcohol" => some .toxicAlcohol
  | "carbon_monoxide" | "carbonMonoxide" => some .carbonMonoxide
  | "opioid_overdose" | "opioidOverdose" => some .opioidOverdose
  | "anticholinergic_burundanga" | "anticholinergicBurundanga" => some .anticholinergicBurundanga
  | _ => none

def getOptStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then none else some s
  | _ => none

def getOptBool (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

def getBoolDefault (j : Json) (k : String) (d : Bool) : Bool :=
  (getOptBool j k).getD d

def getOptNat (j : Json) (k : String) : Option Nat :=
  match j.getObjVal? k with
  | .ok jv =>
    match jv.getNat? with
    | .ok n => some n
    | .error _ => none
  | .error _ => none

def getStrList (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr arr) => arr.toList.filterMap (fun v => match v with | .str s => some s | _ => none)
  | _ => []

def getRedFlags (j : Json) : List RedFlagId :=
  (getStrList j "active_red_flags").filterMap parseRedFlag

def parseClinicalCase (j : Json) : ClinicalCase :=
  let hazard := (getOptStr j "hazard").bind parseHazard |>.getD .unknownSubstance
  let mode := (getOptStr j "policy_mode").bind parsePolicyMode |>.getD .signpostOnly
  { policyMode := mode
    countryCode := (getOptStr j "country_code").map String.toUpper
    subRegionCode := (getOptStr j "sub_region_code").map String.toUpper
    activeRedFlags := getRedFlags j
    intentionalSelfHarm := getBoolDefault j "intentional_self_harm" false
    hasAnySymptoms := getOptBool j "has_any_symptoms"
    hazard := hazard
    maxPossibleDoseMg := getOptNat j "max_possible_dose_mg"
    doseIsConfirmedUpperBound := getOptBool j "dose_is_confirmed_upper_bound"
    minPatientWeightKg := getOptNat j "min_patient_weight_kg"
    patientAgeMonths := getOptNat j "patient_age_months"
    hoursSinceExposure := getOptNat j "hours_since_exposure"
    isStaggeredOrRepeated := getOptBool j "is_staggered_or_repeated"
    hasPriorParacetamol24h := getOptBool j "has_prior_paracetamol_24h"
    hasCoIngestants := getOptBool j "has_co_ingestants"
    hasHepatotoxicityRiskFactors := getOptBool j "has_hepatotoxicity_risk_factors"
    hasChokingOrAirwayHazard := getOptBool j "has_choking_or_airway_hazard"
    canSwallowSafely := getOptBool j "can_swallow_safely"
    spo2Percent := getOptNat j "spo2_percent"
    localMinuteOfDay := getOptNat j "local_minute_of_day"
    isAustralianOrPngElapid := getOptBool j "is_australian_or_png_elapid"
    isBoxJellyfish := getBoolDefault j "is_box_jellyfish" false
    qrsWidened := getBoolDefault j "qrs_widened" false }

def parseCertifiedAdviceForGuard (j : Json) : CertifiedAdvice :=
  let disp := (getOptStr j "disposition").bind parseDisposition |>.getD .callPoisonCenter
  let mode := (getOptStr j "policy_mode").bind parsePolicyMode |>.getD .signpostOnly
  { disposition := disp
    policyMode := mode
    resolvedCountryCode := getOptStr j "resolved_country_code"
    jurisdictionTier := none
    medicalEmergencyNumber := (getOptStr j "medical_emergency_number").getD "112"
    poisonCenterNumbers := getStrList j "poison_center_numbers"
    crisisLineNumbers := getStrList j "crisis_line_numbers"
    requiredProbes := []
    sbarPrepProbes := []
    layFirstAidActions := []
    clinicianHandoffAlerts := []
    forbiddenActions := (getStrList j "forbidden_actions").filterMap parseForbiddenAction
    returnPrecautions := getStrList j "return_precautions" }

def adviceToJson (a : CertifiedAdvice) : Json :=
  Json.mkObj [
    ("disposition", Json.str (dispositionToString a.disposition)),
    ("policy_mode", Json.str (policyModeToString a.policyMode)),
    ("clinical_validation_status", Json.str clinicalValidationStatus),
    ("directory_last_verified_date", Json.str directoryLastVerifiedDate),
    ("resolved_country_code", match a.resolvedCountryCode with | some c => Json.str c | none => Json.null),
    ("jurisdiction_tier", match a.jurisdictionTier with | some t => Json.str (jurisdictionTierToString t) | none => Json.null),
    ("medical_emergency_number", Json.str a.medicalEmergencyNumber),
    ("poison_center_numbers", Json.arr (a.poisonCenterNumbers.toArray.map Json.str)),
    ("crisis_line_numbers", Json.arr (a.crisisLineNumbers.toArray.map Json.str)),
    ("required_probes", Json.arr (a.requiredProbes.toArray.map (fun p => Json.str (probeFieldToString p)))),
    ("sbar_prep_probes", Json.arr (a.sbarPrepProbes.toArray.map (fun p => Json.str (probeFieldToString p)))),
    ("lay_first_aid_actions", Json.arr (a.layFirstAidActions.toArray.map (fun x => Json.str (layActionToString x)))),
    ("clinician_handoff_alerts", Json.arr (a.clinicianHandoffAlerts.toArray.map (fun x => Json.str (clinicianAlertToString x)))),
    ("forbidden_actions", Json.arr (a.forbiddenActions.toArray.map (fun x => Json.str (forbiddenActionToString x)))),
    ("return_precautions", Json.arr (a.returnPrecautions.toArray.map Json.str))
  ]

def validationToJson (r : ReplyValidationResult) : Json :=
  let vJson := r.violations.toArray.map (fun v =>
    Json.mkObj [
      ("code", Json.str (violationKindToString v.kind)),
      ("detail", Json.str v.detail)
    ])
  Json.mkObj [
    ("valid", Json.bool r.valid),
    ("violation_count", Json.num r.violations.length),
    ("violations", Json.arr vJson),
    ("extracted_phone_numbers", Json.arr (r.extractedPhoneNumbers.toArray.map Json.str)),
    ("allowed_phone_numbers", Json.arr (r.allowedPhoneNumbers.toArray.map Json.str)),
    ("verified_by_lean_reply_guard", Json.bool true)
  ]

def directoryToJson (d : CountryDirectoryEntry) : Json :=
  let linesJson := (poisonLines d).toArray.map (fun l =>
    Json.mkObj [
      ("name", Json.str l.name),
      ("dial_digits", match dialDigits l with | some s => Json.str s | none => Json.null),
      ("is_24h", match l.is24h with | some b => Json.bool b | none => Json.null),
      ("open_hours", match l.openHours with
        | some oh => Json.mkObj [("from_min", Json.num oh.fromMin), ("until_min", Json.num oh.untilMin)]
        | none => Json.null)
    ])
  let crisisJson := (verifiedCrisisLines d).toArray.map (fun cl =>
    Json.mkObj [("name", Json.str cl.name), ("number", Json.str cl.numberNationalDigits)])
  Json.mkObj [
    ("country_code", Json.str d.countryCode),
    ("jurisdiction_tier", Json.str (jurisdictionTierToString (jurisdictionTierOf d.countryCode))),
    ("last_verified_date", Json.str directoryLastVerifiedDate),
    ("clinical_validation_status", Json.str clinicalValidationStatus),
    ("medical_emergency_number", Json.str d.medicalEmergencyNumber),
    ("emergency_numbers", Json.arr (d.emergencyNumbers.toArray.map Json.str)),
    ("public_line_available", Json.bool d.publicLineAvailable),
    ("poison_lines", Json.arr linesJson),
    ("out_of_hours_instruction", match d.outOfHoursInstruction with | some s => Json.str s | none => Json.null),
    ("if_no_public_line", match d.ifNoPublicLine with | some s => Json.str s | none => Json.null),
    ("crisis_lines", Json.arr crisisJson),
    ("allowed_number_digits", Json.arr ((allowedNumberDigits (some d)).toArray.map Json.str))
  ]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["lookup", code] =>
    match lookupWorldDirectory code.toUpper with
    | some d => IO.println (directoryToJson d).compress; return 0
    | none => IO.println (Json.mkObj [("error", Json.str s!"Jurisdiction not found: {code}")]).compress; return 1
  | ["list-jurisdictions"] =>
    let codes := allWorldDirectories.toArray.map (fun d => Json.str d.countryCode)
    let t1Count := (allWorldDirectories.filter (fun d => d.countryCode ∈ tier1CountryCodes)).length
    IO.println (Json.mkObj [
      ("count", Json.num allWorldDirectories.length),
      ("tier1_national_clinical_count", Json.num t1Count),
      ("tier2_routing_and_regional_core_count", Json.num (allWorldDirectories.length - t1Count)),
      ("jurisdictions", Json.arr codes)
    ]).compress
    return 0
  | ["validate-reply"] =>
    let stdin ← IO.getStdin
    let raw ← stdin.readToEnd
    match Json.parse raw with
    | .error err => IO.eprintln s!"Invalid JSON input: {err}"; return 1
    | .ok j =>
      let advJson := match j.getObjVal? "certified_advice" with | .ok v => v | .error _ => Json.mkObj []
      let advice := parseCertifiedAdviceForGuard advJson
      let draft := (getOptStr j "draft_reply").getD ""
      let aud := match getOptStr j "audience" with | some "clinician" => Audience.clinician | _ => Audience.lay
      let res := validateReply advice draft aud
      IO.println (validationToJson res).compress
      return 0
  | _ =>
    let stdin ← IO.getStdin
    let raw ← stdin.readToEnd
    match Json.parse raw with
    | .error err => IO.eprintln s!"Invalid JSON input: {err}"; return 1
    | .ok j =>
      let c := parseClinicalCase j
      let advice := decideCase c
      IO.println (adviceToJson advice).compress
      return 0
