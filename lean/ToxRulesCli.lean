import Lean.Data.Json
import ToxRules.DecisionEngine

/-!
# `toxrules-cli` — Compiled Lean 4 Toxicology Decision Engine CLI (Phase 0 Hardened)

Native binary compiled directly from the formally verified `ToxRules.DecisionEngine` module.
Supports `policy_mode` (`signpost_only` default vs. `clinical_home_clearance`), all Phase 0
paracetamol & choking gates, `lay_first_aid_actions` vs. `clinician_handoff_alerts`, automatic
regional snakebite PIT derivation, and explicit `jurisdiction_tier` stratification.
-/

open Lean
open ToxRules
open ToxRules.Routing
open ToxRules.Triage
open ToxRules.DecisionEngine

def dispositionToString : Disposition → String
  | .callAmbulance => "call_ambulance"
  | .goToEmergencyDept => "go_to_emergency_dept"
  | .callPoisonCenter => "call_poison_center"
  | .monitorAtHome => "monitor_at_home"
  | .probeAndAdvise => "probe_and_advise"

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

def probeFieldToString : ProbeField → String
  | .countryCode => "country_code"
  | .redFlagStatus => "red_flag_status"
  | .currentSymptoms => "current_symptoms"
  | .substanceIdentity => "substance_identity"
  | .maxPossibleDoseMg => "max_possible_dose_mg"
  | .doseUpperBoundConfirmation => "dose_upper_bound_confirmation"
  | .minPatientWeightKg => "min_patient_weight_kg"
  | .patientAgeMonths => "patient_age_months"
  | .timeSinceExposure => "time_since_exposure"
  | .priorParacetamol24hAndStaggered => "prior_paracetamol_24h_and_staggered"
  | .coIngestantsAndLiverRisk => "co_ingestants_and_liver_risk"
  | .chokingOrAirwayHazard => "choking_or_airway_hazard"
  | .batteryChildAgeMonths => "battery_child_age_months"
  | .snakeOrBiteLocation => "snake_or_bite_location"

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

def getRedFlags (j : Json) : List RedFlagId :=
  match j.getObjVal? "active_red_flags" with
  | .ok (.arr arr) =>
    arr.toList.filterMap (fun v => match v with | .str s => parseRedFlag s | _ => none)
  | _ => []

def parseClinicalCase (j : Json) : ClinicalCase :=
  let hazard := (getOptStr j "hazard").bind parseHazard |>.getD .unknownSubstance
  let mode := (getOptStr j "policy_mode").bind parsePolicyMode |>.getD .signpostOnly
  { policyMode := mode
    countryCode := (getOptStr j "country_code").map String.toUpper
    activeRedFlags := getRedFlags j
    intentionalSelfHarm := getBoolDefault j "intentional_self_harm" false
    hasAnySymptoms := getOptBool j "has_any_symptoms"
    hazard := hazard
    maxPossibleDoseMg := getOptNat j "max_possible_dose_mg"
    doseIsConfirmedUpperBound := getOptBool j "dose_is_confirmed_upper_bound"
    minPatientWeightKg := getOptNat j "min_patient_weight_kg"
    patientAgeMonths := getOptNat j "patient_age_months"
    hoursSinceExposure := getOptNat j "hours_since_exposure"
    isSingleAcuteNotStaggered := getOptBool j "is_single_acute_not_staggered"
    noPriorParacetamol24h := getOptBool j "no_prior_paracetamol_24h"
    noCoIngestants := getOptBool j "no_co_ingestants"
    noHepatotoxicityRiskFactors := getOptBool j "no_hepatotoxicity_risk_factors"
    noChokingOrAirwayHazard := getOptBool j "no_choking_or_airway_hazard"
    canSwallowSafely := getOptBool j "can_swallow_safely"
    spo2Percent := getOptNat j "spo2_percent"
    localMinuteOfDay := getOptNat j "local_minute_of_day"
    isAustralianOrPngElapid := getOptBool j "is_australian_or_png_elapid"
    isBoxJellyfish := getBoolDefault j "is_box_jellyfish" false
    qrsWidened := getBoolDefault j "qrs_widened" false }

def adviceToJson (a : CertifiedAdvice) : Json :=
  Json.mkObj [
    ("disposition", Json.str (dispositionToString a.disposition)),
    ("policy_mode", Json.str (policyModeToString a.policyMode)),
    ("resolved_country_code", match a.resolvedCountryCode with | some c => Json.str c | none => Json.null),
    ("jurisdiction_tier", match a.jurisdictionTier with | some t => Json.str (jurisdictionTierToString t) | none => Json.null),
    ("medical_emergency_number", Json.str a.medicalEmergencyNumber),
    ("poison_center_numbers", Json.arr (a.poisonCenterNumbers.toArray.map Json.str)),
    ("crisis_line_numbers", Json.arr (a.crisisLineNumbers.toArray.map Json.str)),
    ("required_probes", Json.arr (a.requiredProbes.toArray.map (fun p => Json.str (probeFieldToString p)))),
    ("lay_first_aid_actions", Json.arr (a.layFirstAidActions.toArray.map Json.str)),
    ("clinician_handoff_alerts", Json.arr (a.clinicianHandoffAlerts.toArray.map Json.str)),
    ("forbidden_actions", Json.arr (a.forbiddenActions.toArray.map Json.str)),
    ("return_precautions", Json.arr (a.returnPrecautions.toArray.map Json.str))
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
    Json.mkObj [
      ("name", Json.str cl.name),
      ("number", Json.str cl.numberNationalDigits)
    ])
  Json.mkObj [
    ("country_code", Json.str d.countryCode),
    ("jurisdiction_tier", Json.str (jurisdictionTierToString (jurisdictionTierOf d.countryCode))),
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
    | some d =>
      IO.println (directoryToJson d).compress
      return 0
    | none =>
      IO.println (Json.mkObj [("error", Json.str s!"Jurisdiction not found: {code}")]).compress
      return 1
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
  | _ =>
    let stdin ← IO.getStdin
    let raw ← stdin.readToEnd
    match Json.parse raw with
    | .error err =>
      IO.eprintln s!"Invalid JSON input: {err}"
      return 1
    | .ok j =>
      let c := parseClinicalCase j
      let advice := decideCase c
      IO.println (adviceToJson advice).compress
      return 0
