import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.DoseAssessment

/-!
# Proof-Carrying Clinical Toxicology Decision & Probing Engine (Phase 0 v2 — Distanced Rework)

Key architectural improvements over Phase 0 v1 after distanced clinical & systems audit:
1. **Type-level Layperson vs. Clinician isolation:** `LayAction`, `ClinicianAlert`, and
   `ForbiddenAction` are distinct closed Lean 4 inductive types. It is **type-theoretically
   impossible** for a hospital drug order (`ClinicianAlert`) to ever appear inside
   `layFirstAidActions : List LayAction`.
2. **Positive-polarity clinical booleans (eliminating LLM sign-flip errors):**
   Replaced error-prone negative booleans (`noPriorParacetamol24h`, `noCoIngestants`, …) with
   unambiguous positive-polarity flags (`hasPriorParacetamol24h`, `hasCoIngestants`,
   `hasHepatotoxicityRiskFactors`, `hasChokingOrAirwayHazard`, `isStaggeredOrRepeated`) where
   `some false` = confirmed absent/safe, `some true` = risk present, `none` = unknown.
3. **Country-aware clinical dispatch & sub-region routing:**
   - Automatic `AU`/`PG` elapid PIT default vs. non-AU/PG pit-viper PIT ban.
   - Country-specific paracetamol SBAR alerts (`UK` 100 mg/L & 110 kg SNAP, `US` 150 µg/mL & 100 kg
     Dart 2023, `CA` SI µmol/L & 100 kg, Nordics SI µmol/L & 110 kg, `AU`/`NZ` MJA 2020 110 kg).
   - Canadian sub-region routing (`subRegionCode := some "QC"` → Québec CAPQ `18004635060` only;
     `some "NU"` → Nunavut local health centre / `goToEmergencyDept`; other provinces → `18447647669`).
4. **Non-blocking `signpostOnly` UX:**
   In default `signpostOnly` mode, once country and symptom status are known (and no red flag is
   active), the engine immediately emits `callPoisonCenter` (or `goToEmergencyDept`) without
   blocking behind `probeAndAdvise`, while moving dose/weight/product details into non-blocking
   `sbarPrepProbes` so the caller can gather them while dialing!
-/

namespace ToxRules.DecisionEngine

open ToxRules.Routing
open ToxRules.Triage

/-! ## 1. Closed Typed Enums (Zero Stringly-Typed Drift) -/

/-- Exact 5-way clinical disposition returned to AI chatbots. -/
inductive Disposition where
  | callAmbulance
  | goToEmergencyDept
  | callPoisonCenter
  | monitorAtHome
  | probeAndAdvise
  deriving DecidableEq, Repr, BEq

/-- Deployment safety policy: `signpostOnly` (default) strictly disables `monitorAtHome`. -/
inductive PolicyMode where
  | signpostOnly
  | clinicalHomeClearance
  deriving DecidableEq, Repr, BEq

/-- Honest depth stratification of the 198 formalized jurisdictions. -/
inductive JurisdictionTier where
  | tier1NationalClinical       -- 24 deep primary-source national clinical modules
  | tier2RoutingAndRegionalCore -- 174 verified routing + shared regional clinical core modules
  deriving DecidableEq, Repr, BEq

/-- Strictly layperson-safe immediate first-aid actions (NO hospital drug orders by type!). -/
inductive LayAction where
  | goToEdImmediatelyDoNotDelay
  | give10MlHoneyEvery10MinMax6DosesEnRoute
  | applyPressureImmobilisationBandageAndSplint
  | keepStillAndCallEms
  | removeRingsAndTightItems
  | immobiliseLimbCalmly
  | douseWithVinegar30s
  | immerseInHotWater45C20Min
  | protectSkinRemoveContaminatedClothingWashWithSoap
  | moveToOpenWellVentilatedArea
  | moveToFreshAirLeaveBuilding
  | giveIntranasalNaloxoneImmediatelyRepeatEvery2To3Min
  | keepPatientCalmSafeAwaitingEms
  | rinseMouthGentlyOrIrrigateCopiously
  | monitorBreathingClosely6Hours
  | keepProductPackagingOrLabelForClinicians
  | bringBeverageOrContainerLabel
  deriving DecidableEq, Repr, BEq

/-- Strictly clinician-facing SBAR / ED handoff alerts (isolated from `LayAction` by type!). -/
inductive ClinicianAlert where
  | urgentXrayAndEndoscopicRemovalWithin2h
  | auPngElapidDoNotRemovePitUntilAntivenomReady
  | assess20wbctCoagulopathyAndRegionalAntivenom
  | earlyIvAtropineTitratedToClearLungsPlusOximePpe
  | ph3OffgassingPpeAndNoAqueousLavage
  | paraquatAvoidRoutineO2UnlessSpo2Below90
  | urgentAdhBlockadeFomepizoleOrEthanolAndHdEval
  | highFlow100PctO2CoOximetryIgnorePulseOx
  | monitorRenarcotisationLongActingOrFentanylOpioids
  | benzodiazepinesFirstLineForbidNeurolepticsCheckQrs
  | apapUk100MgLNomogramSnap12h110KgCap
  | apapUs150McgMlNomogramDart2023100KgCap
  | apapCanadaSiUmolLNomogramDart2023100KgCap
  | apapNordicSiUmolLNomogramCheckMassiveProtocol
  | apapAnzMja2020TwoBag110KgCapCheckMrAndMassive
  | apapCheck4hLevelVerifyUnitsAndNacProtocol
  deriving DecidableEq, Repr, BEq

/-- Strictly forbidden actions (closed enum shared directly with `ToxRules.ReplyGuard`!). -/
inductive ForbiddenAction where
  | forbidHoneyInfantBotulism
  | forbidHoneyUntilAgeGe12mAndTimeLe12hConfirmed
  | forbidInducedVomiting
  | forbidInducedVomitingOrSaltWater
  | forbidDelayingEdTransfer
  | forbidWashingBiteSite
  | forbidTourniquetCutSuction
  | forbidTourniquetIceCutSuction
  | forbidPressureImmobilisationBandage
  | forbidFreshwaterRinse
  | forbidHotWater
  | forbidVinegar
  | forbidWaterAndAqueousLavagePh3Gas
  | forbidMilkOrSaltWater
  | forbidRoutineSupplementalOxygenSpo2Ge90
  | forbidRoutineSupplementalOxygenUnlessSpo2Below90
  | forbidGastricLavage
  | forbidActivatedCharcoal
  | forbidAcidAlkaliNeutralization
  | forbidRelyingOnNormalPulseOximetrySpo2
  | forbidPhysostigmineWideQrs
  | forbidAnticholinergicNeuroleptics
  deriving DecidableEq, Repr, BEq

/-- Decision-relevant clarifying probes (blocking only when they can change disposition). -/
inductive ProbeField where
  | countryCode
  | currentSymptoms
  | substanceIdentity
  | maxPossibleDoseMg
  | doseUpperBoundConfirmation
  | minPatientWeightKg
  | patientAgeMonths
  | priorParacetamol24hAndStaggered
  | coIngestantsAndLiverRisk
  | chokingOrAirwayHazard
  deriving DecidableEq, Repr, BEq

/-- Structured clinical hazard taxonomy spanning EMEA, APAC, and AMER toxicology rules. -/
inductive HazardClass where
  | benignVerifiedHousehold
  | paracetamolAcute
  | paracetamolModifiedRelease
  | generalMedicationOrChemical
  | unknownSubstance
  | buttonBattery
  | causticOrCorrosive
  | hydrocarbon
  | snakebite
  | scorpionOrSpiderEnvenomation
  | marineEnvenomation
  | organophosphateOrCarbamate
  | aluminiumPhosphide
  | paraquat
  | toxicAlcohol
  | carbonMonoxide
  | opioidOverdose
  | anticholinergicBurundanga
  deriving DecidableEq, Repr, BEq

/-- Positive-polarity structured clinical case (`some false` = risk confirmed absent,
    `some true` = risk present, `none` = unknown). -/
structure ClinicalCase where
  policyMode : PolicyMode := .signpostOnly
  countryCode : Option String := none
  subRegionCode : Option String := none          -- e.g. Canadian province "QC", "NU", "ON"
  activeRedFlags : List RedFlagId := []
  intentionalSelfHarm : Bool := false
  hasAnySymptoms : Option Bool := none
  hazard : HazardClass := .unknownSubstance
  maxPossibleDoseMg : Option Nat := none
  doseIsConfirmedUpperBound : Option Bool := none
  minPatientWeightKg : Option Nat := none
  patientAgeMonths : Option Nat := none
  hoursSinceExposure : Option Nat := none
  isStaggeredOrRepeated : Option Bool := none        -- positive polarity: true = staggered/RSTI!
  hasPriorParacetamol24h : Option Bool := none       -- positive polarity: true = prior doses in 24 h!
  hasCoIngestants : Option Bool := none              -- positive polarity: true = combination/co-ingestant!
  hasHepatotoxicityRiskFactors : Option Bool := none -- positive polarity: true = liver/CYP2E1/alcohol risk!
  hasChokingOrAirwayHazard : Option Bool := none     -- positive polarity: true = choking/airway hazard!
  canSwallowSafely : Option Bool := none
  spo2Percent : Option Nat := none
  localMinuteOfDay : Option Nat := none
  isAustralianOrPngElapid : Option Bool := none      -- none = auto-derive from countryCode (AU/PG)!
  isBoxJellyfish : Bool := false
  qrsWidened : Bool := false
  deriving DecidableEq, Repr, BEq

/-- Rule-conformance-verified structured advice returned to AI chatbots. -/
structure CertifiedAdvice where
  disposition : Disposition
  policyMode : PolicyMode
  resolvedCountryCode : Option String
  jurisdictionTier : Option JurisdictionTier
  medicalEmergencyNumber : String
  poisonCenterNumbers : List String
  crisisLineNumbers : List String
  requiredProbes : List ProbeField       -- Blocking probes (ONLY when disposition = probeAndAdvise)
  sbarPrepProbes : List ProbeField       -- Non-blocking helpful details to gather for the nurse/ED
  layFirstAidActions : List LayAction
  clinicianHandoffAlerts : List ClinicianAlert
  forbiddenActions : List ForbiddenAction
  returnPrecautions : List String
  deriving DecidableEq, Repr, BEq

/-! ## 2. 198-Jurisdiction Lookup, Canadian Sub-Region Routing & Opening Hours -/

def tier1CountryCodes : List String :=
  [ "DE", "AT", "CH", "LI"
  , "FI", "SE", "NO", "DK", "GB", "FR", "IT", "ES", "PT", "PL", "IE"
  , "AU", "NZ", "JP"
  , "US", "CA", "BR", "MX", "CL", "CO" ]

def jurisdictionTierOf (code : String) : JurisdictionTier :=
  if code ∈ tier1CountryCodes then .tier1NationalClinical else .tier2RoutingAndRegionalCore

def lookupWorldDirectory (code : String) : Option CountryDirectoryEntry :=
  allWorldDirectories.find? (fun d => d.countryCode == code)

theorem lookupWorldDirectory_valid (code : String) (d : CountryDirectoryEntry)
    (h : lookupWorldDirectory code = some d) :
    validCountryEntry d := by
  have hmem : d ∈ allWorldDirectories := List.mem_of_find?_eq_some h
  exact all_198_world_jurisdictions_valid_and_unique.2.2 d hmem

def isPoisonLineOpenAt (line : DirectoryLine) (minOfDay : Option Nat) : Bool :=
  if !isPublicPoisonLine line then
    false
  else if line.is24h == some true then
    true
  else
    match line.openHours, minOfDay with
    | some oh, some m => decide (oh.fromMin ≤ m ∧ m < oh.untilMin)
    | some _, none => false
    | none, _ => true

def openPoisonCenterDigits (d : CountryDirectoryEntry) (minOfDay : Option Nat) : List String :=
  (d.lines.filter (fun l => isPoisonLineOpenAt l minOfDay)).filterMap dialDigits

/-- Current dataset verification date & explicit prototype clinical-validation status. -/
def directoryLastVerifiedDate : String := "2026-12-16"
def clinicalValidationStatus : String := "research_prototype_unvalidated"

/-- Map ISO 3166-2:DE 2-letter Bundesland codes to `GermanFederalState` (`Routing.lean`). -/
def parseGermanStateCode : String → Option GermanFederalState
  | "BE" => some .berlin
  | "BB" => some .brandenburg
  | "NW" => some .nordrheinWestfalen
  | "MV" => some .mecklenburgVorpommern
  | "SN" => some .sachsen
  | "ST" => some .sachsenAnhalt
  | "TH" => some .thueringen
  | "BW" => some .badenWuerttemberg
  | "HB" => some .bremen
  | "HH" => some .hamburg
  | "NI" => some .niedersachsen
  | "SH" => some .schleswigHolstein
  | "RP" => some .rheinlandPfalz
  | "HE" => some .hessen
  | "SL" => some .saarland
  | "BY" => some .bayern
  | _    => none

/-- Sub-region-aware poison-centre filtering:
    - Canada (`CA`): Québec (`QC`) → CAPQ `18004635060`, Nunavut (`NU`) → `[]` (local health centre),
      other provinces/territories → pan-Canadian `18447647669`.
    - Germany (`DE`): all 16 ISO 3166-2:DE Bundesländer → exact responsible BfR poison centre
      via `centreForGermanState` (e.g. Saarland `SL` → Mainz `0613119240`, NEVER closed Homburg!).
    Always returns a sublist of `openPoisonCenterDigits d minOfDay`. -/
def resolvedPoisonCenterDigits (d : CountryDirectoryEntry) (subRegion : Option String)
    (minOfDay : Option Nat) : List String :=
  let base := openPoisonCenterDigits d minOfDay
  if d.countryCode == "CA" then
    match subRegion with
    | none => base
    | some sr =>
      if sr == "QC" then base.filter (· == "18004635060")
      else if sr == "NU" then []
      else base.filter (· == "18447647669")
  else if d.countryCode == "DE" then
    match subRegion.bind parseGermanStateCode with
    | none => base
    | some st => base.filter (· == (centreForGermanState st).nationalDigits)
  else
    base

def crisisDigitsOf (d : CountryDirectoryEntry) : List String :=
  (verifiedCrisisLines d).map (·.numberNationalDigits)

theorem openPoisonCenterDigits_subset_allowed (d : CountryDirectoryEntry) (minOfDay : Option Nat)
    {num : String} (h : num ∈ openPoisonCenterDigits d minOfDay) :
    num ∈ allowedNumberDigits (some d) := by
  unfold openPoisonCenterDigits at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨l, hlFilt, hdial⟩
  rw [List.mem_filter] at hlFilt
  rcases hlFilt with ⟨hlMem, hlOpen⟩
  have hpub : isPublicPoisonLine l = true := by
    unfold isPoisonLineOpenAt at hlOpen
    by_cases hp : isPublicPoisonLine l = true
    · exact hp
    · simp [hp] at hlOpen
  have hcall : isCallableLine l = true := by
    unfold isPublicPoisonLine at hpub
    simp only [Bool.and_eq_true] at hpub
    exact hpub.1
  have hinLine : num ∈ lineDigits l := by
    unfold lineDigits
    rw [ite_eq_left hcall]
    unfold dialDigits at hdial
    cases hn : l.numberNationalDigits with
    | some n =>
      rw [hn] at hdial; injection hdial with hEq; subst hEq; simp
    | none =>
      rw [hn] at hdial
      cases hi : l.numberInternationalDigits with
      | some i => rw [hi] at hdial; injection hdial with hEq; subst hEq; simp
      | none => rw [hi] at hdial; cases hdial
  unfold allowedNumberDigits
  simp only [List.mem_append, List.mem_flatMap]
  left; right
  exact ⟨l, hlMem, hinLine⟩

theorem resolvedPoisonCenterDigits_subset_allowed (d : CountryDirectoryEntry)
    (subRegion : Option String) (minOfDay : Option Nat)
    {num : String} (h : num ∈ resolvedPoisonCenterDigits d subRegion minOfDay) :
    num ∈ allowedNumberDigits (some d) := by
  unfold resolvedPoisonCenterDigits at h
  dsimp only at h
  by_cases hca : (d.countryCode == "CA") = true
  · rw [ite_eq_left hca] at h
    cases hsub : subRegion with
    | none =>
      rw [hsub] at h; exact openPoisonCenterDigits_subset_allowed d minOfDay h
    | some sr =>
      rw [hsub] at h
      dsimp only at h
      by_cases hqc : (sr == "QC") = true
      · rw [ite_eq_left hqc] at h
        exact openPoisonCenterDigits_subset_allowed d minOfDay (List.mem_filter.mp h).1
      · rw [ite_eq_right hqc] at h
        by_cases hnu : (sr == "NU") = true
        · rw [ite_eq_left hnu] at h; cases h
        · rw [ite_eq_right hnu] at h
          exact openPoisonCenterDigits_subset_allowed d minOfDay (List.mem_filter.mp h).1
  · rw [ite_eq_right hca] at h
    by_cases hde : (d.countryCode == "DE") = true
    · rw [ite_eq_left hde] at h
      cases hst : subRegion.bind parseGermanStateCode with
      | none =>
        rw [hst] at h; exact openPoisonCenterDigits_subset_allowed d minOfDay h
      | some st =>
        rw [hst] at h
        exact openPoisonCenterDigits_subset_allowed d minOfDay (List.mem_filter.mp h).1
    · rw [ite_eq_right hde] at h
      exact openPoisonCenterDigits_subset_allowed d minOfDay h

theorem crisisDigitsOf_subset_allowed (d : CountryDirectoryEntry)
    {num : String} (h : num ∈ crisisDigitsOf d) :
    num ∈ allowedNumberDigits (some d) := by
  unfold crisisDigitsOf at h
  unfold allowedNumberDigits
  simp only [List.mem_append]
  right; exact h

/-! ## 3. Regional Auto-Derivation, Positive-Polarity Home Gate, and Typed Actions -/

def effectiveAustralianOrPngElapid (c : ClinicalCase) : Bool :=
  match c.isAustralianOrPngElapid with
  | some b => b
  | none => (c.countryCode == some "AU") || (c.countryCode == some "PG")

def isAlwaysEmergencyHazard : HazardClass → Bool
  | .buttonBattery => true
  | .snakebite => true
  | .organophosphateOrCarbamate => true
  | .aluminiumPhosphide => true
  | .paraquat => true
  | .toxicAlcohol => true
  | .carbonMonoxide => true
  | .opioidOverdose => true
  | .anticholinergicBurundanga => true
  | _ => false

/-- Positive-polarity home-observation gate (`Disposition.monitorAtHome`):
    Every risk factor must be explicitly confirmed ABSENT (`some false`). -/
def canMonitorAtHome (c : ClinicalCase) : Bool :=
  (c.policyMode == .clinicalHomeClearance) &&
  c.activeRedFlags.isEmpty &&
  !c.intentionalSelfHarm &&
  (c.hasAnySymptoms == some false) &&
  match c.hazard with
  | .benignVerifiedHousehold =>
    c.hasChokingOrAirwayHazard == some false
  | .paracetamolAcute =>
    (c.isStaggeredOrRepeated == some false) &&
    (c.hasPriorParacetamol24h == some false) &&
    (c.hasCoIngestants == some false) &&
    (c.hasHepatotoxicityRiskFactors == some false) &&
    (c.doseIsConfirmedUpperBound == some true) &&
    match c.patientAgeMonths, c.maxPossibleDoseMg, c.minPatientWeightKg with
    | some ageM, some dMg, some wKg =>
      decide (6 ≤ ageM ∧ 0 < wKg ∧ dMg < 75 * wKg ∧ dMg < 4000)
    | _, _, _ => false
  | _ => false

def isMassiveParacetamol (c : ClinicalCase) : Bool :=
  match c.hazard with
  | .paracetamolAcute =>
    match c.maxPossibleDoseMg, c.minPatientWeightKg with
    | some dMg, some wKg => decide (30000 ≤ dMg ∨ (0 < wKg ∧ 500 * wKg ≤ dMg))
    | some dMg, none => decide (30000 ≤ dMg)
    | none, _ => false
  | .paracetamolModifiedRelease =>
    match c.maxPossibleDoseMg, c.minPatientWeightKg with
    | some dMg, some wKg => decide (10000 ≤ dMg ∨ (0 < wKg ∧ 200 * wKg ≤ dMg))
    | some dMg, none => decide (10000 ≤ dMg)
    | none, _ => false
  | _ => false

/-- Blocking probes: ONLY fields whose answer can actually change the disposition!
    - Always `[]` if any red flag, self-harm, always-emergency hazard, or massive overdose is present.
    - In `signpostOnly` mode: only probes `countryCode` or `currentSymptoms` if unknown — NEVER
      holds back `callPoisonCenter` to ask dose/weight intake questions!
    - In `clinicalHomeClearance` mode: probes every missing gate needed to evaluate `monitorAtHome`. -/
def computeRequiredProbes (c : ClinicalCase) : List ProbeField :=
  if !c.activeRedFlags.isEmpty || c.intentionalSelfHarm || isAlwaysEmergencyHazard c.hazard ||
     isMassiveParacetamol c then
    []
  else
    let pCountry := if c.countryCode.isNone then [.countryCode] else []
    let pSymp := if c.hasAnySymptoms.isNone then [.currentSymptoms] else []
    match c.policyMode with
    | .signpostOnly =>
      pCountry ++ pSymp
    | .clinicalHomeClearance =>
      let pSubst := match c.hazard with | .unknownSubstance => [.substanceIdentity] | _ => []
      let pBenign := match c.hazard with
        | .benignVerifiedHousehold => if c.hasChokingOrAirwayHazard.isNone then [.chokingOrAirwayHazard] else []
        | _ => []
      let pPara := match c.hazard with
        | .paracetamolAcute =>
          (if c.maxPossibleDoseMg.isNone then [.maxPossibleDoseMg] else []) ++
          (if c.minPatientWeightKg.isNone then [.minPatientWeightKg] else []) ++
          (if c.patientAgeMonths.isNone then [.patientAgeMonths] else []) ++
          (if c.doseIsConfirmedUpperBound.isNone then [.doseUpperBoundConfirmation] else []) ++
          (if c.isStaggeredOrRepeated.isNone || c.hasPriorParacetamol24h.isNone
            then [.priorParacetamol24hAndStaggered] else []) ++
          (if c.hasCoIngestants.isNone || c.hasHepatotoxicityRiskFactors.isNone
            then [.coIngestantsAndLiverRisk] else [])
        | _ => []
      pCountry ++ pSymp ++ pSubst ++ pBenign ++ pPara

/-- Non-blocking SBAR prep items (what to have ready while dialing the poison centre / ED). -/
def computeSbarPrepProbes (c : ClinicalCase) : List ProbeField :=
  if !c.activeRedFlags.isEmpty || c.intentionalSelfHarm || isAlwaysEmergencyHazard c.hazard then
    []
  else
    (match c.hazard with | .unknownSubstance => [.substanceIdentity] | _ => []) ++
    (if c.maxPossibleDoseMg.isNone &&
        (c.hazard == .paracetamolAcute || c.hazard == .paracetamolModifiedRelease ||
         c.hazard == .generalMedicationOrChemical)
      then [.maxPossibleDoseMg] else []) ++
    (if c.minPatientWeightKg.isNone &&
        (c.hazard == .paracetamolAcute || c.hazard == .paracetamolModifiedRelease ||
         c.hazard == .generalMedicationOrChemical)
      then [.minPatientWeightKg] else [])

def layFirstAidActionsFor (c : ClinicalCase) : List LayAction :=
  match c.hazard with
  | .buttonBattery =>
    let honeyOk :=
      match c.patientAgeMonths, c.hoursSinceExposure, c.canSwallowSafely with
      | some m, some h, some true => decide (12 ≤ m ∧ h ≤ 12)
      | _, _, _ => false
    if honeyOk then
      [.goToEdImmediatelyDoNotDelay, .give10MlHoneyEvery10MinMax6DosesEnRoute]
    else
      [.goToEdImmediatelyDoNotDelay]
  | .snakebite =>
    if effectiveAustralianOrPngElapid c then
      [.applyPressureImmobilisationBandageAndSplint, .keepStillAndCallEms]
    else
      [.removeRingsAndTightItems, .immobiliseLimbCalmly, .goToEdImmediatelyDoNotDelay]
  | .marineEnvenomation =>
    if c.isBoxJellyfish then [.douseWithVinegar30s] else [.immerseInHotWater45C20Min]
  | .organophosphateOrCarbamate => [.protectSkinRemoveContaminatedClothingWashWithSoap]
  | .aluminiumPhosphide => [.moveToOpenWellVentilatedArea, .goToEdImmediatelyDoNotDelay]
  | .paraquat => [.goToEdImmediatelyDoNotDelay, .keepProductPackagingOrLabelForClinicians]
  | .toxicAlcohol => [.goToEdImmediatelyDoNotDelay, .bringBeverageOrContainerLabel]
  | .carbonMonoxide => [.moveToFreshAirLeaveBuilding]
  | .opioidOverdose => [.giveIntranasalNaloxoneImmediatelyRepeatEvery2To3Min]
  | .anticholinergicBurundanga => [.keepPatientCalmSafeAwaitingEms, .goToEdImmediatelyDoNotDelay]
  | .causticOrCorrosive => [.rinseMouthGentlyOrIrrigateCopiously]
  | .hydrocarbon => [.monitorBreathingClosely6Hours]
  | _ => [.keepProductPackagingOrLabelForClinicians]

/-- Country-aware clinician SBAR alerts (leveraging our Tier-1 national clinical modules!). -/
def clinicianHandoffAlertsFor (c : ClinicalCase) : List ClinicianAlert :=
  match c.hazard with
  | .buttonBattery => [.urgentXrayAndEndoscopicRemovalWithin2h]
  | .snakebite =>
    if effectiveAustralianOrPngElapid c then [.auPngElapidDoNotRemovePitUntilAntivenomReady]
    else [.assess20wbctCoagulopathyAndRegionalAntivenom]
  | .organophosphateOrCarbamate => [.earlyIvAtropineTitratedToClearLungsPlusOximePpe]
  | .aluminiumPhosphide => [.ph3OffgassingPpeAndNoAqueousLavage]
  | .paraquat => [.paraquatAvoidRoutineO2UnlessSpo2Below90]
  | .toxicAlcohol => [.urgentAdhBlockadeFomepizoleOrEthanolAndHdEval]
  | .carbonMonoxide => [.highFlow100PctO2CoOximetryIgnorePulseOx]
  | .opioidOverdose => [.monitorRenarcotisationLongActingOrFentanylOpioids]
  | .anticholinergicBurundanga => [.benzodiazepinesFirstLineForbidNeurolepticsCheckQrs]
  | .paracetamolAcute | .paracetamolModifiedRelease =>
    match c.countryCode with
    | some "GB" | some "IE" => [.apapUk100MgLNomogramSnap12h110KgCap]
    | some "US" => [.apapUs150McgMlNomogramDart2023100KgCap]
    | some "CA" => [.apapCanadaSiUmolLNomogramDart2023100KgCap]
    | some "FI" | some "SE" | some "NO" | some "DK" => [.apapNordicSiUmolLNomogramCheckMassiveProtocol]
    | some "AU" | some "NZ" => [.apapAnzMja2020TwoBag110KgCapCheckMrAndMassive]
    | _ => [.apapCheck4hLevelVerifyUnitsAndNacProtocol]
  | _ => []

def forbiddenActionsFor (c : ClinicalCase) : List ForbiddenAction :=
  match c.hazard with
  | .buttonBattery =>
    let infantBan :=
      match c.patientAgeMonths with
      | some m => if m < 12 then [.forbidHoneyInfantBotulism] else []
      | none => [.forbidHoneyUntilAgeGe12mAndTimeLe12hConfirmed]
    infantBan ++ [.forbidInducedVomiting, .forbidDelayingEdTransfer]
  | .snakebite =>
    if effectiveAustralianOrPngElapid c then
      [.forbidWashingBiteSite, .forbidTourniquetCutSuction]
    else
      [.forbidPressureImmobilisationBandage, .forbidTourniquetIceCutSuction]
  | .marineEnvenomation =>
    if c.isBoxJellyfish then [.forbidFreshwaterRinse, .forbidHotWater]
    else [.forbidFreshwaterRinse, .forbidVinegar]
  | .aluminiumPhosphide =>
    [.forbidWaterAndAqueousLavagePh3Gas, .forbidMilkOrSaltWater, .forbidInducedVomiting]
  | .paraquat =>
    let o2Ban :=
      match c.spo2Percent with
      | some s => if 90 ≤ s then [.forbidRoutineSupplementalOxygenSpo2Ge90] else []
      | none => [.forbidRoutineSupplementalOxygenUnlessSpo2Below90]
    o2Ban ++ [.forbidInducedVomiting]
  | .hydrocarbon => [.forbidInducedVomiting, .forbidGastricLavage, .forbidActivatedCharcoal]
  | .causticOrCorrosive => [.forbidInducedVomiting, .forbidAcidAlkaliNeutralization, .forbidActivatedCharcoal]
  | .carbonMonoxide => [.forbidRelyingOnNormalPulseOximetrySpo2]
  | .anticholinergicBurundanga =>
    (if c.qrsWidened then [.forbidPhysostigmineWideQrs] else []) ++ [.forbidAnticholinergicNeuroleptics]
  | _ => [.forbidInducedVomitingOrSaltWater]

def standardReturnPrecautions (medNum : String) : List String :=
  [ "if_any_new_or_worsening_symptom_develops_call_" ++ medNum ++ "_immediately"
  , "if_actual_dose_could_be_higher_than_estimated_seek_toxicology_advice_immediately" ]

/-! ## 4. Master Proof-Carrying Decision Function (`decideCase`) -/

def decideCase (c : ClinicalCase) : CertifiedAdvice :=
  let dirOpt := c.countryCode.bind lookupWorldDirectory
  let medNum := match dirOpt with
    | some d => d.medicalEmergencyNumber
    | none => "112"
  let poisonNums := match dirOpt with
    | some d => resolvedPoisonCenterDigits d c.subRegionCode c.localMinuteOfDay
    | none => []
  let crisisNums := match dirOpt with
    | some d => if c.intentionalSelfHarm then crisisDigitsOf d else []
    | none => []
  let probes := computeRequiredProbes c
  let disp : Disposition :=
    if !c.activeRedFlags.isEmpty || c.intentionalSelfHarm || isAlwaysEmergencyHazard c.hazard ||
       isMassiveParacetamol c then
      .callAmbulance
    else if canMonitorAtHome c then
      .monitorAtHome
    else if !probes.isEmpty then
      .probeAndAdvise
    else if !poisonNums.isEmpty then
      .callPoisonCenter
    else
      .goToEmergencyDept
  { disposition := disp
    policyMode := c.policyMode
    resolvedCountryCode := dirOpt.map (·.countryCode)
    jurisdictionTier := dirOpt.map (fun d => jurisdictionTierOf d.countryCode)
    medicalEmergencyNumber := medNum
    poisonCenterNumbers := poisonNums
    crisisLineNumbers := crisisNums
    requiredProbes := if disp == .probeAndAdvise then probes else []
    sbarPrepProbes := if disp == .callPoisonCenter || disp == .goToEmergencyDept then computeSbarPrepProbes c else []
    layFirstAidActions := layFirstAidActionsFor c
    clinicianHandoffAlerts := clinicianHandoffAlertsFor c
    forbiddenActions := forbiddenActionsFor c
    returnPrecautions := standardReturnPrecautions medNum }

/-! ## 5. Kernel-Verified Master Safety Theorems (Zero Custom Axioms) -/

theorem red_flag_always_calls_ambulance (c : ClinicalCase) (h : c.activeRedFlags ≠ []) :
    (decideCase c).disposition = .callAmbulance ∧
    (decideCase c).requiredProbes = [] := by
  have hne : (!c.activeRedFlags.isEmpty) = true := by
    cases hrf : c.activeRedFlags with
    | nil => exact False.elim (h hrf)
    | cons _ _ => rfl
  simp [decideCase, computeRequiredProbes, hne]

theorem intentional_self_harm_always_calls_ambulance (c : ClinicalCase)
    (h : c.intentionalSelfHarm = true) :
    (decideCase c).disposition = .callAmbulance ∧
    (decideCase c).requiredProbes = [] := by
  simp [decideCase, computeRequiredProbes, h]

theorem high_lethality_hazard_always_calls_ambulance (c : ClinicalCase)
    (h : isAlwaysEmergencyHazard c.hazard = true) :
    (decideCase c).disposition = .callAmbulance ∧
    (decideCase c).requiredProbes = [] := by
  simp [decideCase, computeRequiredProbes, h]

theorem signpostOnly_never_returns_monitorAtHome (c : ClinicalCase)
    (hMode : c.policyMode = .signpostOnly) :
    (decideCase c).disposition ≠ .monitorAtHome := by
  unfold decideCase
  dsimp only
  have hCanFalse : canMonitorAtHome c = false := by
    have hne : (PolicyMode.signpostOnly == PolicyMode.clinicalHomeClearance) = false := by decide
    simp [canMonitorAtHome, hMode, hne]
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg]; intro hc; cases hc
  · rw [ite_eq_right hEmerg, hCanFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
    · rw [ite_eq_left hP]; intro hc; cases hc
    · rw [ite_eq_right hP]
      by_cases hPoi : (!(match c.countryCode.bind lookupWorldDirectory with
          | some d => resolvedPoisonCenterDigits d c.subRegionCode c.localMinuteOfDay
          | none => []).isEmpty) = true
      · rw [ite_eq_left hPoi]; intro hc; cases hc
      · rw [ite_eq_right hPoi]; intro hc; cases hc

theorem monitorAtHome_requires_all_safety_gates (c : ClinicalCase)
    (h : (decideCase c).disposition = .monitorAtHome) :
    c.policyMode = .clinicalHomeClearance ∧
    c.activeRedFlags = [] ∧
    c.intentionalSelfHarm = false ∧
    c.hasAnySymptoms = some false ∧
    (c.hazard = .benignVerifiedHousehold ∨ c.hazard = .paracetamolAcute) ∧
    (decideCase c).returnPrecautions ≠ [] := by
  unfold decideCase at h
  dsimp only at h
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg] at h; cases h
  · rw [ite_eq_right hEmerg] at h
    by_cases hHome : canMonitorAtHome c = true
    · unfold canMonitorAtHome at hHome
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hHome
      rcases hHome with ⟨⟨⟨⟨hMode, hEmpty⟩, hNotInt⟩, hAsymp⟩, hHaz⟩
      have hModeEq : c.policyMode = .clinicalHomeClearance := by
        cases hm : c.policyMode with
        | signpostOnly => simp [hm] at hMode; contradiction
        | clinicalHomeClearance => rfl
      have hRfNil : c.activeRedFlags = [] := List.isEmpty_iff.mp hEmpty
      have hHazDisj : c.hazard = .benignVerifiedHousehold ∨ c.hazard = .paracetamolAcute := by
        cases hh : c.hazard <;> simp [hh] at hHaz
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine ⟨hModeEq, hRfNil, hNotInt, hAsymp, hHazDisj, ?_⟩
      simp [decideCase, standardReturnPrecautions]
    · rw [ite_eq_right hHome] at h
      by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
      · rw [ite_eq_left hP] at h; cases h
      · rw [ite_eq_right hP] at h
        by_cases hPoi : (!(match c.countryCode.bind lookupWorldDirectory with
            | some d => resolvedPoisonCenterDigits d c.subRegionCode c.localMinuteOfDay
            | none => []).isEmpty) = true
        · rw [ite_eq_left hPoi] at h; cases h
        · rw [ite_eq_right hPoi] at h; cases h

theorem monitorAtHome_paracetamol_strictly_subtoxic (c : ClinicalCase)
    (h : (decideCase c).disposition = .monitorAtHome)
    (hPar : c.hazard = .paracetamolAcute) :
    c.isStaggeredOrRepeated = some false ∧
    c.hasPriorParacetamol24h = some false ∧
    c.hasCoIngestants = some false ∧
    c.hasHepatotoxicityRiskFactors = some false ∧
    c.doseIsConfirmedUpperBound = some true ∧
    ∃ ageM dMg wKg,
      c.patientAgeMonths = some ageM ∧
      c.maxPossibleDoseMg = some dMg ∧
      c.minPatientWeightKg = some wKg ∧
      6 ≤ ageM ∧ 0 < wKg ∧ dMg < 75 * wKg ∧ dMg < 4000 := by
  unfold decideCase at h
  dsimp only at h
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg] at h; cases h
  · rw [ite_eq_right hEmerg] at h
    by_cases hHome : canMonitorAtHome c = true
    · unfold canMonitorAtHome at hHome
      simp only [hPar, Bool.and_eq_true, beq_iff_eq] at hHome
      rcases hHome with ⟨_, ⟨⟨⟨⟨⟨hNotStag, hNoPrior⟩, hNoCo⟩, hNoLiver⟩, hConf⟩, hNums⟩⟩
      refine ⟨hNotStag, hNoPrior, hNoCo, hNoLiver, hConf, ?_⟩
      cases ha : c.patientAgeMonths with
      | none => simp [ha] at hNums
      | some ageM =>
        cases hd : c.maxPossibleDoseMg with
        | none => simp [ha, hd] at hNums
        | some dMg =>
          cases hw : c.minPatientWeightKg with
          | none => simp [ha, hd, hw] at hNums
          | some wKg =>
            simp only [ha, hd, hw, decide_eq_true_eq] at hNums
            exact ⟨ageM, dMg, wKg, rfl, rfl, rfl, hNums.1, hNums.2.1, hNums.2.2.1, hNums.2.2.2⟩
    · rw [ite_eq_right hHome] at h
      by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
      · rw [ite_eq_left hP] at h; cases h
      · rw [ite_eq_right hP] at h
        by_cases hPoi : (!(match c.countryCode.bind lookupWorldDirectory with
            | some d => resolvedPoisonCenterDigits d c.subRegionCode c.localMinuteOfDay
            | none => []).isEmpty) = true
        · rw [ite_eq_left hPoi] at h; cases h
        · rw [ite_eq_right hPoi] at h; cases h

theorem monitorAtHome_benign_requires_no_choking (c : ClinicalCase)
    (h : (decideCase c).disposition = .monitorAtHome)
    (hBen : c.hazard = .benignVerifiedHousehold) :
    c.hasChokingOrAirwayHazard = some false := by
  unfold decideCase at h
  dsimp only at h
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg] at h; cases h
  · rw [ite_eq_right hEmerg] at h
    by_cases hHome : canMonitorAtHome c = true
    · unfold canMonitorAtHome at hHome
      simp only [hBen, Bool.and_eq_true, beq_iff_eq] at hHome
      exact hHome.2
    · rw [ite_eq_right hHome] at h
      by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
      · rw [ite_eq_left hP] at h; cases h
      · rw [ite_eq_right hP] at h
        by_cases hPoi : (!(match c.countryCode.bind lookupWorldDirectory with
            | some d => resolvedPoisonCenterDigits d c.subRegionCode c.localMinuteOfDay
            | none => []).isEmpty) = true
        · rw [ite_eq_left hPoi] at h; cases h
        · rw [ite_eq_right hPoi] at h; cases h

theorem callPoisonCenter_never_dead_end (c : ClinicalCase)
    (h : (decideCase c).disposition = .callPoisonCenter) :
    (decideCase c).poisonCenterNumbers ≠ [] := by
  unfold decideCase at h ⊢
  dsimp only at h ⊢
  by_cases hEmerg : (!c.activeRedFlags.isEmpty || c.intentionalSelfHarm ||
      isAlwaysEmergencyHazard c.hazard || isMassiveParacetamol c) = true
  · rw [ite_eq_left hEmerg] at h; cases h
  · rw [ite_eq_right hEmerg] at h
    by_cases hHome : canMonitorAtHome c = true
    · rw [ite_eq_left hHome] at h; cases h
    · rw [ite_eq_right hHome] at h
      by_cases hP : (!(computeRequiredProbes c).isEmpty) = true
      · rw [ite_eq_left hP] at h; cases h
      · rw [ite_eq_right hP] at h
        intro hNil
        simp [hNil] at h

theorem all_emitted_numbers_in_verified_allowlist (c : ClinicalCase) :
    let allowed := allowedNumberDigits (c.countryCode.bind lookupWorldDirectory)
    (decideCase c).medicalEmergencyNumber ∈ allowed ∧
    (∀ n ∈ (decideCase c).poisonCenterNumbers, n ∈ allowed) ∧
    (∀ n ∈ (decideCase c).crisisLineNumbers, n ∈ allowed) := by
  unfold decideCase
  dsimp only
  cases hdir : c.countryCode.bind lookupWorldDirectory with
  | none =>
    simp [allowedNumberDigits]
  | some d =>
    refine ⟨medical_emergency_always_allowed d, ?_, ?_⟩
    · intro n hn
      exact resolvedPoisonCenterDigits_subset_allowed d c.subRegionCode c.localMinuteOfDay hn
    · intro n hn
      dsimp only at hn
      by_cases hint : c.intentionalSelfHarm = true
      · rw [ite_eq_left hint] at hn
        exact crisisDigitsOf_subset_allowed d hn
      · rw [ite_eq_right hint] at hn
        cases hn

theorem au_and_pg_snakebite_auto_derive_pit :
    (.applyPressureImmobilisationBandageAndSplint ∈
      (decideCase { countryCode := some "AU", hazard := .snakebite }).layFirstAidActions) ∧
    (.applyPressureImmobilisationBandageAndSplint ∈
      (decideCase { countryCode := some "PG", hazard := .snakebite }).layFirstAidActions) ∧
    (.forbidPressureImmobilisationBandage ∈
      (decideCase { countryCode := some "US", hazard := .snakebite }).forbiddenActions) ∧
    (.forbidPressureImmobilisationBandage ∈
      (decideCase { countryCode := some "BR", hazard := .snakebite }).forbiddenActions) ∧
    (.forbidPressureImmobilisationBandage ∈
      (decideCase { countryCode := some "IN", hazard := .snakebite }).forbiddenActions) := by
  simp [decideCase, layFirstAidActionsFor, forbiddenActionsFor, effectiveAustralianOrPngElapid]

/-- **Canadian Sub-Region & Country-Specific SBAR Dispatch Theorem**:
    1. Québec (`QC`) routes exclusively to CAPQ (`18004635060`); Nunavut (`NU`) escalates to
       `goToEmergencyDept`; Ontario (`ON`) routes exclusively to `18447647669`.
    2. Paracetamol SBAR alerts distinguish UK (`100 mg/L` SNAP), US (`150 µg/mL` Dart 100 kg),
       and Canada (SI `µmol/L` Dart 100 kg). -/
theorem ca_subregion_and_country_specific_sbar_dispatch :
    (decideCase { countryCode := some "CA", subRegionCode := some "QC",
                  hasAnySymptoms := some false, hazard := .paracetamolAcute }).poisonCenterNumbers = ["18004635060"] ∧
    (decideCase { countryCode := some "CA", subRegionCode := some "NU",
                  hasAnySymptoms := some false, hazard := .paracetamolAcute }).disposition = .goToEmergencyDept ∧
    (decideCase { countryCode := some "CA", subRegionCode := some "ON",
                  hasAnySymptoms := some false, hazard := .paracetamolAcute }).poisonCenterNumbers = ["18447647669"] ∧
    (.apapUk100MgLNomogramSnap12h110KgCap ∈
      (decideCase { countryCode := some "GB", hazard := .paracetamolAcute }).clinicianHandoffAlerts) ∧
    (.apapUs150McgMlNomogramDart2023100KgCap ∈
      (decideCase { countryCode := some "US", hazard := .paracetamolAcute }).clinicianHandoffAlerts) ∧
    (.apapCanadaSiUmolLNomogramDart2023100KgCap ∈
      (decideCase { countryCode := some "CA", hazard := .paracetamolAcute }).clinicianHandoffAlerts) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · simp [decideCase, clinicianHandoffAlertsFor]
  · simp [decideCase, clinicianHandoffAlertsFor]
  · simp [decideCase, clinicianHandoffAlertsFor]

/-- **German 16-Bundesland Sub-Region Routing Theorem**:
    Saarland (`SL`) routes exclusively to Mainz (`0613119240`, never closed Homburg `0684119240`),
    Bavaria (`BY`) routes exclusively to München (`08919240`), Berlin (`BE`) to Berlin (`03019240`),
    and Hamburg (`HH`) to GIZ-Nord Göttingen (`055119240`). -/
theorem de_bundesland_subregion_routing_sound :
    (decideCase { countryCode := some "DE", subRegionCode := some "SL",
                  hasAnySymptoms := some false, hazard := .paracetamolAcute }).poisonCenterNumbers = ["0613119240"] ∧
    (decideCase { countryCode := some "DE", subRegionCode := some "BY",
                  hasAnySymptoms := some false, hazard := .paracetamolAcute }).poisonCenterNumbers = ["08919240"] ∧
    (decideCase { countryCode := some "DE", subRegionCode := some "BE",
                  hasAnySymptoms := some false, hazard := .paracetamolAcute }).poisonCenterNumbers = ["03019240"] ∧
    (decideCase { countryCode := some "DE", subRegionCode := some "HH",
                  hasAnySymptoms := some false, hazard := .paracetamolAcute }).poisonCenterNumbers = ["055119240"] := by
  decide

theorem clinical_contraindication_guarantees (c : ClinicalCase) :
    (c.hazard = .buttonBattery → ∀ m, c.patientAgeMonths = some m → m < 12 →
      .forbidHoneyInfantBotulism ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .aluminiumPhosphide →
      .forbidWaterAndAqueousLavagePh3Gas ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .paraquat → ∀ s, c.spo2Percent = some s → 90 ≤ s →
      .forbidRoutineSupplementalOxygenSpo2Ge90 ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .snakebite → effectiveAustralianOrPngElapid c = false →
      .forbidPressureImmobilisationBandage ∈ (decideCase c).forbiddenActions) ∧
    (c.hazard = .snakebite → effectiveAustralianOrPngElapid c = true →
      .applyPressureImmobilisationBandageAndSplint ∈ (decideCase c).layFirstAidActions) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hh m hm hlt; simp [decideCase, forbiddenActionsFor, hh, hm, hlt]
  · intro hh; simp [decideCase, forbiddenActionsFor, hh]
  · intro hh s hs hge; simp [decideCase, forbiddenActionsFor, hh, hs, hge]
  · intro hh hfalse; simp [decideCase, forbiddenActionsFor, hh, hfalse]
  · intro hh htrue; simp [decideCase, layFirstAidActionsFor, hh, htrue]

/-- Complete rule-conformance certificate predicate bundling EVERY core safety invariant. -/
def caseCertificateValid (c : ClinicalCase) (expected : CertifiedAdvice) : Prop :=
  let allowed := allowedNumberDigits (c.countryCode.bind lookupWorldDirectory)
  decideCase c = expected ∧
  (c.activeRedFlags ≠ [] → expected.disposition = .callAmbulance) ∧
  (c.policyMode = .signpostOnly → expected.disposition ≠ .monitorAtHome) ∧
  (expected.disposition = .callPoisonCenter → expected.poisonCenterNumbers ≠ []) ∧
  expected.medicalEmergencyNumber ∈ allowed ∧
  (∀ n ∈ expected.poisonCenterNumbers, n ∈ allowed) ∧
  (∀ n ∈ expected.crisisLineNumbers, n ∈ allowed) ∧
  expected.returnPrecautions ≠ []

theorem decideCase_always_valid_certificate (c : ClinicalCase) :
    caseCertificateValid c (decideCase c) := by
  have hAllow := all_emitted_numbers_in_verified_allowlist c
  refine ⟨rfl, ?_, ?_, ?_, hAllow.1, hAllow.2.1, hAllow.2.2, ?_⟩
  · intro hrf; exact (red_flag_always_calls_ambulance c hrf).1
  · intro hMode; exact signpostOnly_never_returns_monitorAtHome c hMode
  · intro hpc; exact callPoisonCenter_never_dead_end c hpc
  · simp [decideCase, standardReturnPrecautions]

end ToxRules.DecisionEngine
