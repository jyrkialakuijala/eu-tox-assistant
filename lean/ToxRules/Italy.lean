import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.BodyMass
import ToxRules.DoseAssessment
import ToxRules.Finland
import ToxRules.Sweden
import ToxRules.Norway
import ToxRules.Denmark
import ToxRules.UK
import ToxRules.France

/-!
# Italian Clinical Emergency Toxicology Rules (`IT` — ISS / CAV Milano / CAV Pavia / Bambino Gesù / SIMEU)

Formalizes the clinical emergency toxicology rules used in Italy, sourced from:
- **Istituto Superiore di Sanità (ISS)** (ISS CNSC directory — 10 official regional
  Centri Antiveleni [CAV]: Milano Niguarda, Pavia Maugeri, Bergamo, Verona, Firenze
  Careggi, Roma Gemelli, Roma Umberto I, Roma Bambino Gesù, Napoli Cardarelli, Foggia),
  **NUE `112`**, and **Telefono Amico Italia (`02 2327 2327`)**.
- **Ministero della Salute**, **ISSalute**, **CAV Ospedale Niguarda (Milano)**,
  **CAV IRCCS Maugeri (Pavia)**, **Ospedale Pediatrico Bambino Gesù / SIP**, and **SIMEU**.

Modules formalized here:
1. **Italian Viper Bite (*morso di vipera* — *Vipera aspis*, *V. berus*, *V. ammodytes*,
   *V. ursinii*)**:
   - Clinical severity Grades 0–3: Grade 0 dry bite requires **`8–12 h`** hospital
     observation (stricter than France's `6 h` dry-bite minimum!) with no antivenom;
     Grade 1 localized oedema requires hospital monitoring without routine antivenom;
     Grade 2 regional oedema / moderate systemic signs evaluates i.v. *siero antivipera*;
     Grade 3 extensive oedema / shock mandates ICU + i.v. *siero antivipera*.
   - **Signature Italian safety ban**: pre-hospital, pharmacy, or intramuscular/local
     *siero antivipera* is **STRICTLY FORBIDDEN** (`allowPreHospitalAntivenom = false`,
     `allowImOrLocalAntivenom = false`) because of severe anaphylactic shock risk
     (hospital specialist i.v. administration only).
   - Prohibits tourniquet (*laccio emostatico*), incisions, suction, and alcoholic
     disinfectants on the wound.
2. **Button Battery (*pila a bottone* — Ospedale Pediatrico Bambino Gesù / SIP)**:
   - Always `Urgency.emergency` (`112` / Pediatric ED; oesophageal burn/perforation
     risk within `2 h`).
   - Honey (`10 mL` every `10 min`, max `6` doses = `60 mL`) ONLY if `age ≥ 12 m`
     (NEVER `< 12 m` infant botulism!), `< 12 h`, conscious & able to swallow, never
     delaying ED; NO vomiting, NO other food/drink.
   - Extends the cross-European infant-honey theorem to **7 countries**
     (`IT`, `FR`, `UK`, `DK`, `NO`, `FI` vs. `SE`).
3. **Wild Mushroom Poisoning (*intossicazione da funghi* — ISS / CAV Milano / ASL
   Ispettorati Micologici)**:
   - Long-latency (`> 6 h`) syndromes (*sindrome falloidea* `6–24 h`, thermostable
     α-amanitin surviving cooking & freezing; *sindrome orellanica* `36–408 h` / `3–17 d`
     delayed acute renal failure) mandate immediate emergency care; being asymptomatic
     at `4 h` never excludes lethal Italian mushrooms.
4. **Activated Charcoal (*carbone attivo* — CAV / Humanitas / Unife)**:
   - Strict contraindications: impaired consciousness / aspiration risk, intestinal
     obstruction, caustics (*caustici*), hydrocarbons (*idrocarburi*); mandatory CAV/`112`
     medical guidance before lay use.
5. **Paracetamol (CAV Milano Niguarda / CAV Pavia)**:
   - Acute toxic dose `> 150 mg/kg` (or `> 10 g` adults); Rumack–Matthew valid for single
     acute known-time ingestion at `≥ 4 h`; i.v. NAC `300 mg/kg` over `20–21 h`
     (2-bag `200 + 100` = 3-bag `150 + 50 + 100` = `300 mg/kg`).
6. **Italian Clause-Bounded Negation Safety (`ancora` = "still")**:
   - 8th verified European language: proves `italian_ancora_never_negates`
     (*"e ancora [incosciente]"*, *"ha ancora [difficolta a respirare]"* stay `emergency`!).
-/

namespace ToxRules.Italy

open ToxRules.DoseAssessment
open ToxRules.Finland
open ToxRules.Sweden
open ToxRules.Norway
open ToxRules.Denmark
open ToxRules.UK
open ToxRules.France

/-! ## 1. Italian Viper Bite (*morso di vipera*) — Grades 0–3 & Hospital-Only Antivenom -/

/-- Clinical grading of Italian viper envenomation (*Vipera aspis*, *V. berus*,
    *V. ammodytes*, *V. ursinii*), matching ISS / CAV Milano Niguarda / CAV Pavia / SIMEU. -/
inductive ItViperGrade where
  | grade0DryBite                   -- Fang marks only, no oedema or systemic signs
  | grade1LocalOedema               -- Localized oedema around bite, no systemic signs
  | grade2RegionalOrModerateSystemic -- Regional limb oedema and/or moderate GI/hypotension
  | grade3ExtensiveOrShock          -- Extensive oedema reaching trunk and/or shock/coagulopathy
  deriving DecidableEq, Repr, BEq

def ItViperGrade.level : ItViperGrade → Nat
  | .grade0DryBite                    => 0
  | .grade1LocalOedema                => 1
  | .grade2RegionalOrModerateSystemic => 2
  | .grade3ExtensiveOrShock           => 3

structure ItViperManagement where
  urgency : Urgency
  minHospitalObsHours : Nat           -- Grade 0: 8–12 h; Grade ≥ 1: ≥ 24 h
  evaluateHospitalIvAntivenom : Bool  -- Hospital i.v. siero antivipera only (Grades 2–3)
  primaryIcuAndAntivenom : Bool       -- Grade 3 urgent ICU + primary antivenom indication
  allowPreHospitalAntivenom : Bool    -- ALWAYS false in Italy (anaphylaxis risk!)
  allowImOrLocalAntivenom : Bool      -- ALWAYS false (i.v. specialist hospital use only)
  forbidLaccioEmostaticoIncisionSuctionAlcohol : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact Italian ISS / CAV / SIMEU management decision from clinical severity grade. -/
def manageItViperEnvenomation (g : ItViperGrade) : ItViperManagement :=
  match g with
  | .grade0DryBite =>
    { urgency := .urgent
      minHospitalObsHours := 8
      evaluateHospitalIvAntivenom := false
      primaryIcuAndAntivenom := false
      allowPreHospitalAntivenom := false
      allowImOrLocalAntivenom := false
      forbidLaccioEmostaticoIncisionSuctionAlcohol := true }
  | .grade1LocalOedema =>
    { urgency := .urgent
      minHospitalObsHours := 24
      evaluateHospitalIvAntivenom := false
      primaryIcuAndAntivenom := false
      allowPreHospitalAntivenom := false
      allowImOrLocalAntivenom := false
      forbidLaccioEmostaticoIncisionSuctionAlcohol := true }
  | .grade2RegionalOrModerateSystemic =>
    { urgency := .emergency
      minHospitalObsHours := 24
      evaluateHospitalIvAntivenom := true
      primaryIcuAndAntivenom := false
      allowPreHospitalAntivenom := false
      allowImOrLocalAntivenom := false
      forbidLaccioEmostaticoIncisionSuctionAlcohol := true }
  | .grade3ExtensiveOrShock =>
    { urgency := .emergency
      minHospitalObsHours := 24
      evaluateHospitalIvAntivenom := true
      primaryIcuAndAntivenom := true
      allowPreHospitalAntivenom := false
      allowImOrLocalAntivenom := false
      forbidLaccioEmostaticoIncisionSuctionAlcohol := true }

/-- **Italian Viper-Bite Safety & Hospital-Only Antivenom Theorem**:
    1. Hospital i.v. *siero antivipera* is evaluated IF AND ONLY IF Grade ≥ 2.
    2. Pre-hospital / pharmacy / autonomous and IM/local antivenom are STRICTLY FORBIDDEN
       across ALL severity grades (anaphylactic shock hazard).
    3. Every viper bite requires at least `8 h` hospital observation (`≥ urgent`) and
       forbids tourniquet (*laccio emostatico*), incision, suction, and alcohol. -/
theorem it_viper_grade_and_hospital_only_antivenom (g : ItViperGrade) :
    ((manageItViperEnvenomation g).evaluateHospitalIvAntivenom = true ↔ 2 ≤ g.level) ∧
    ((manageItViperEnvenomation g).primaryIcuAndAntivenom = true ↔ g = .grade3ExtensiveOrShock) ∧
    (manageItViperEnvenomation g).allowPreHospitalAntivenom = false ∧
    (manageItViperEnvenomation g).allowImOrLocalAntivenom = false ∧
    8 ≤ (manageItViperEnvenomation g).minHospitalObsHours ∧
    Urgency.urgent ≤ (manageItViperEnvenomation g).urgency ∧
    (manageItViperEnvenomation g).forbidLaccioEmostaticoIncisionSuctionAlcohol = true := by
  cases g <;> decide

/-- **Cross-European Viper Observation Theorem (`IT` vs. `FR`)**:
    Italy's Grade 0 dry-bite hospital observation minimum (`8 h`, range `8–12 h`) is
    strictly longer than France's Grade 0 minimum (`6 h`). -/
theorem it_dry_bite_observation_stricter_than_france :
    (manageFrViperEnvenomation .grade0DryBite).minHospitalObsHours <
    (manageItViperEnvenomation .grade0DryBite).minHospitalObsHours := by
  decide

/-! ## 2. Button Battery (*pila a bottone*) — Bambino Gesù / SIP & 7-Country Comparison -/

structure ItButtonBatteryGuidance where
  urgency : Urgency
  esophagealBurnWindowHours : Nat     -- Severe burns / perforation possible within 2 h
  forbidEmesis : Bool
  forbidOtherFoodOrDrink : Bool
  allowHoneyEnRoute : Bool
  honeyDoseMl : Nat                   -- 10 mL (2 teaspoons) every 10 min
  honeyMaxDoses : Nat                 -- Up to 6 doses (60 mL total)
  delayTransportForHoney : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact Ospedale Pediatrico Bambino Gesù / SIP button-battery triage:
    - Always `Urgency.emergency` (`112` / Pediatric ED immediately).
    - Honey (`10 mL` q10 min, max `6` doses) ONLY if `age ≥ 12 m` (infant botulism ban
      `< 12 m`), ingestion `< 12 h`, fully conscious & able to swallow, and honey is
      immediately at hand without delaying transport. -/
def triageItButtonBattery (inp : UkButtonBatteryInput) : ItButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours < 12) &&
    inp.fullyConsciousAbleToSwallowNoAirwayDistress &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    esophagealBurnWindowHours := 2
    forbidEmesis := true
    forbidOtherFoodOrDrink := true
    allowHoneyEnRoute := honeyOk
    honeyDoseMl := if honeyOk then 10 else 0
    honeyMaxDoses := if honeyOk then 6 else 0
    delayTransportForHoney := false }

theorem it_button_battery_always_112_and_infant_safe (inp : UkButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triageItButtonBattery inp).urgency = .emergency ∧
    (triageItButtonBattery inp).esophagealBurnWindowHours = 2 ∧
    (triageItButtonBattery inp).forbidEmesis = true ∧
    (triageItButtonBattery inp).forbidOtherFoodOrDrink = true ∧
    (triageItButtonBattery inp).delayTransportForHoney = false ∧
    (triageItButtonBattery inp).allowHoneyEnRoute = false := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [triageItButtonBattery, hnot]⟩

/-- Maximum total honey volume when permitted (`10 mL × 6 doses = 60 mL`). -/
theorem it_honey_max_total_volume_60ml (inp : UkButtonBatteryInput) :
    (triageItButtonBattery inp).honeyDoseMl * (triageItButtonBattery inp).honeyMaxDoses ≤ 60 := by
  unfold triageItButtonBattery
  by_cases h : (decide (12 ≤ inp.ageMonths) && decide (inp.timeSinceIngestionHours < 12) &&
      inp.fullyConsciousAbleToSwallowNoAirwayDistress && inp.honeyImmediatelyAvailable) = true
  · simp [h]
  · have hf : (decide (12 ≤ inp.ageMonths) && decide (inp.timeSinceIngestionHours < 12) &&
        inp.fullyConsciousAbleToSwallowNoAirwayDistress && inp.honeyImmediatelyAvailable) = false := by
      cases hval : (decide (12 ≤ inp.ageMonths) && decide (inp.timeSinceIngestionHours < 12) &&
          inp.fullyConsciousAbleToSwallowNoAirwayDistress && inp.honeyImmediatelyAvailable)
      · rfl
      · exact False.elim (h hval)
    simp [hf]

/-- **7-Country European Button-Battery Infant-Honey Theorem (`IT`, `FR`, `UK`, `DK`, `NO`, `FI`, `SE`)**:
    For a 6-month-old infant 1 h post-ingestion with honey on hand, ALL 7 countries force
    `Urgency.emergency` with zero transport delay; Italy, France, UK, Denmark, Norway, and
    Finland strictly forbid honey `< 12 m` (infant botulism), while Swedish regional guidance
    permits it. -/
theorem seven_country_button_battery_comparison :
    let ukFrItCase : UkButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        fullyConsciousAbleToSwallowNoAirwayDistress := true, honeyImmediatelyAvailable := true }
    let fiSeCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    let noDkCase : NoButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        suspectedEstablishedEsophagealInjury := false,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triageItButtonBattery ukFrItCase).urgency = .emergency ∧
    (triageItButtonBattery ukFrItCase).allowHoneyEnRoute = false ∧
    (triageFrButtonBattery ukFrItCase).allowHoneyEnRoute = false ∧
    (triageUkButtonBattery ukFrItCase).allowHoneyEnRoute = false ∧
    (triageDkButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageNoButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageButtonBattery fiSeCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery fiSeCase).allowHoneyEnRoute = true := by
  decide

/-! ## 3. Wild Mushroom Poisoning (*intossicazione da funghi*) — ISS / CAV Milano / ASL -/

/-- Major lethal long-latency Italian mushroom syndromes (ISS / ISSalute / CAV Milano Niguarda). -/
inductive ItLethalMushroomSyndrome where
  | sindromeFalloidea   -- Amanita phalloides / verna / virosa (thermostable α-amanitin, 6–24 h)
  | sindromeOrellanica  -- Cortinarius orellanus / speciosissimus (orellanine, 36 h – 17 d)
  deriving DecidableEq, Repr, BEq

def ItLethalMushroomSyndrome.minLatencyHours : ItLethalMushroomSyndrome → Nat
  | .sindromeFalloidea  => 6
  | .sindromeOrellanica => 36

def ItLethalMushroomSyndrome.maxLatencyHours : ItLethalMushroomSyndrome → Nat
  | .sindromeFalloidea  => 24
  | .sindromeOrellanica => 408  -- 17 days

/-- Thermostability of α-amanitin & orellanine: neither cooking nor freezing destroys them. -/
def ItLethalMushroomSyndrome.destroyedByCookingOrFreezing : ItLethalMushroomSyndrome → Bool
  | .sindromeFalloidea  => false
  | .sindromeOrellanica => false

structure ItMushroomPresentation where
  hasSymptoms : Bool
  symptomOnsetHours : Nat
  uninspectedByAslMycologist : Bool
  suspectedLethalSpecies : Bool
  deriving Repr

structure ItMushroomTriage where
  urgency : Urgency
  longLatencyOver6h : Bool
  forbidEmesisAndMilkOrAlcohol : Bool
  saveRemainsForAslMycologist : Bool
  deriving DecidableEq, Repr, BEq

/-- Italian ISS / CAV Milano triage rule:
    - Any symptoms appearing `> 6 h` (*lunga latenza*) after mushroom ingestion OR any
      suspected lethal species (*Amanita phalloides/verna/virosa*, *Cortinarius*) forces
      immediate `Urgency.emergency` (`112` / ED + CAV).
    - Even early (`≤ 6 h`) or currently asymptomatic uninspected wild mushroom ingestion
      is at least `Urgency.urgent` (never wait for symptoms; never induce vomiting or give
      milk/alcohol; save raw/cooked remains for ASL Ispettorato Micologico). -/
def triageItMushroom (p : ItMushroomPresentation) : ItMushroomTriage :=
  let longLat := p.hasSymptoms && decide (6 < p.symptomOnsetHours)
  { urgency := if longLat || p.suspectedLethalSpecies then .emergency else .urgent
    longLatencyOver6h := longLat
    forbidEmesisAndMilkOrAlcohol := true
    saveRemainsForAslMycologist := true }

theorem it_mushroom_long_latency_emergency (p : ItMushroomPresentation)
    (hSym : p.hasSymptoms = true) (hDelay : 6 < p.symptomOnsetHours) :
    (triageItMushroom p).urgency = .emergency ∧
    (triageItMushroom p).longLatencyOver6h = true ∧
    (triageItMushroom p).forbidEmesisAndMilkOrAlcohol = true ∧
    (triageItMushroom p).saveRemainsForAslMycologist = true := by
  simp [triageItMushroom, hSym, hDelay]

/-- **Early-Asymptomatic Safety Theorem**:
    Being completely asymptomatic at `4 h` post-meal is strictly earlier than the minimum
    latency of BOTH *sindrome falloidea* (`6 h`) and *sindrome orellanica* (`36 h`), and
    neither toxin is destroyed by cooking or freezing. -/
theorem early_asymptomatic_never_excludes_italian_lethal_mushrooms (s : ItLethalMushroomSyndrome) :
    4 < s.minLatencyHours ∧
    s.minLatencyHours < s.maxLatencyHours ∧
    s.destroyedByCookingOrFreezing = false := by
  cases s <;> decide

/-! ## 4. Activated Charcoal (*carbone attivo*) — CAV / Humanitas / Unife -/

inductive ItCharcoalSubstanceClass where
  | adsorbable
  | caustic      -- Acidi / basi forti (caustici): CONTRAINDICATED (obscures endoscopy)
  | hydrocarbon  -- Idrocarburi / petrolio / cherosene: CONTRAINDICATED (aspiration pneumonitis)
  | nonAdsorbable -- Metalli, alcoli, litio, ferro: ineffective
  deriving DecidableEq, Repr, BEq

structure ItCharcoalContext where
  substanceClass : ItCharcoalSubstanceClass
  impairedConsciousnessOrAspirationRisk : Bool
  intestinalObstructionOrPerforation : Bool
  cavOrPhysicianGuidanceGiven : Bool
  deriving Repr

inductive ItCharcoalDecision where
  | contraindicated
  | ineffectiveDoNotGive
  | callCavFirst
  | considerUnderMedicalGuidance
  deriving DecidableEq, Repr, BEq

def decideItActivatedCharcoal (ctx : ItCharcoalContext) : ItCharcoalDecision :=
  if ctx.impairedConsciousnessOrAspirationRisk || ctx.intestinalObstructionOrPerforation then
    .contraindicated
  else
    match ctx.substanceClass with
    | .caustic | .hydrocarbon => .contraindicated
    | .nonAdsorbable => .ineffectiveDoNotGive
    | .adsorbable =>
      if ctx.cavOrPhysicianGuidanceGiven then .considerUnderMedicalGuidance
      else .callCavFirst

theorem it_charcoal_safety_invariants (ctx : ItCharcoalContext) :
    (ctx.impairedConsciousnessOrAspirationRisk = true → decideItActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.intestinalObstructionOrPerforation = true → decideItActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.substanceClass = .caustic → decideItActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.substanceClass = .hydrocarbon → decideItActivatedCharcoal ctx = .contraindicated) ∧
    (ctx.cavOrPhysicianGuidanceGiven = false → decideItActivatedCharcoal ctx ≠ .considerUnderMedicalGuidance) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [decideItActivatedCharcoal, h]
  · intro h; simp [decideItActivatedCharcoal, h]
  · intro h; unfold decideItActivatedCharcoal
    split
    · rfl
    · simp [h]
  · intro h; unfold decideItActivatedCharcoal
    split
    · rfl
    · simp [h]
  · intro h; unfold decideItActivatedCharcoal
    split
    · intro heq; cases heq
    · cases ctx.substanceClass <;> simp [h]

/-! ## 5. Italian Paracetamol Thresholds & i.v. NAC Regimen — CAV Milano / CAV Pavia -/

def itParacetamolAcutePerKg : Q := mgPerKg 150
def itParacetamolAdultAbsKg : Q := grams 10
def itNacTotalPerKg         : Q := mgPerKg 300
def itNac2BagTotalPerKg     : Q := mgPerKg 200 + mgPerKg 100
def itNac3BagTotalPerKg     : Q := mgPerKg 150 + mgPerKg 50 + mgPerKg 100

/-- Exact rational verification:
    - Italy's standard acute paracetamol thresholds (`150 mg/kg`, `10 g` adult) are bounded
      below by the conservative DACH/core thresholds (`140 mg/kg`, `7.5 g`).
    - Both Italian 2-bag (`200 + 100 mg/kg`, 20 h) and classic 3-bag (`150 + 50 + 100 mg/kg`,
      21 h) i.v. NAC regimens deliver identically `300 mg/kg` total NAC. -/
theorem it_paracetamol_thresholds_and_nac_equivalence :
    mgPerKg 140 ≤ itParacetamolAcutePerKg ∧
    deciGrams 75 ≤ itParacetamolAdultAbsKg ∧
    Q.equiv itNac2BagTotalPerKg itNacTotalPerKg ∧
    Q.equiv itNac3BagTotalPerKg itNacTotalPerKg := by
  decide

/-! ## 6. Italian Clause-Bounded Negation Safety (`ancora` = "still") -/

/-- Italian negators (normalized ASCII). Crucially, `"ancora"` ("still") is NEVER a negator! -/
def italianNegators : List String :=
  [ "non", "mai", "nessun", "nessuno", "nessuna", "senza", "ne" ]

def checkItalianNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ italianNegators then some token else none
  else none

def italianNegatorInClause (prefixTokens : List String) : Option String :=
  match checkItalianNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkItalianNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkItalianNegatorAt prefixTokens 3

/-- Safety theorem: Italian `"ancora"` ("still") NEVER negates a red flag. -/
theorem italian_ancora_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ italianNegators) :
    italianNegatorInClause (xs ++ ["ancora"]) = none := by
  have h1 : checkItalianNegatorAt (xs ++ ["ancora"]) 1 = none := by
    unfold checkItalianNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ancora"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ancora"])[(xs ++ ["ancora"]).length - 1] = "ancora" := by
      simp [List.getElem_append_right]
    have hnv : "ancora" ∉ italianNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkItalianNegatorAt (xs ++ ["ancora"]) d = none := by
    intro d hd
    unfold checkItalianNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ancora"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ancora"])[(xs ++ ["ancora"]).length - d] = xs[(xs ++ ["ancora"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ancora"]).length - d] ∉ italianNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [italianNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete Italian adversarial examples (8th European language verified!):
    - `"e ancora [incosciente]"` ("is still unconscious") → NOT negated (stays emergency!)
    - `"ha ancora [difficolta a respirare]"` ("still has breathing difficulty") → NOT negated!
    - `"non e [incosciente]"` ("is not unconscious") → negated by `"non"` -/
theorem italian_negation_examples :
    italianNegatorInClause ["e", "ancora"] = none ∧
    italianNegatorInClause ["ha", "ancora"] = none ∧
    italianNegatorInClause ["non", "e"] = some "non" := by
  decide

end ToxRules.Italy
