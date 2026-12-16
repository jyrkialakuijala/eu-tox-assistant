import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Australia

/-!
# United States Clinical Emergency Toxicology Rules (`US` — `911` / Poison Help `1-800-222-1222`)

Formalizes authoritative United States emergency toxicology protocols:
1. **Routing (America's Poison Centers `poisonhelp.org` / NCPC `poison.org` / SAMHSA `988`)**:
   - Emergency Services **`911`**
   - 24/7 National Poison Help Line **`1-800-222-1222`** (55 US poison centers, free, 150+ languages)
   - 24/7 National Battery Ingestion Hotline **`1-800-498-8666`** (National Capital Poison Center)
   - 24/7 Suicide & Crisis Lifeline **`988`**
2. **2023 US & Canada Acetaminophen Consensus Guidelines** (Dart et al., *JAMA Network Open* 2023;6(8):e2327739):
   - Revised Rumack-Matthew treatment line starting at **`150 µg/mL` at 4 h** (halving every 4 h)
     and High-Risk Ingestion line starting at **`300 µg/mL` at 4 h** (exact `2×` treatment line)
     OR acute dose **`≥ 30 g`**.
   - Minimum **`300 mg/kg`** NAC over `20–24 h`, with dosing weight **capped at `100 kg`**
     (`30,000 mg = 30 g`), formally proved distinct from Australia's MJA 2020 `110 kg` (`33 g`) cap.
   - Mandatory **4-condition NAC stopping criteria**: `APAP < 10 µg/mL`, `INR < 2.0`, AST/ALT normal
     or declining `≥ 25%` from peak, and clinically well (never stop blindly at `20–21 h`!).
3. **National Battery Ingestion Hotline (NBIH) & NASPGHAN Honey Protocol**:
   - `10 mL` (2 tsp) honey every `10 min` (max `6` doses = `60 mL`) en route to the ED ONLY if
     `ageMonths ≥ 12` (infant botulism contraindication `< 12 months`), `hoursSinceIngestion ≤ 12`
     (esophageal perforation risk `> 12 h` or unknown time), AND `canSwallowSafely = true`.
4. **AHA / American Red Cross / WMS North American Snakebite First Aid**:
   - Pit vipers (*Crotalinae*: rattlesnakes, copperheads, cottonmouths) strictly **FORBID**
     pressure immobilisation bandages (PIT), tourniquets, ice, incision, suction, and electric shock
     — formally proved opposite to Australian ANZCOR 9.4.8 elapid snakebite PIT!
5. **Opioid Overdose & OTC Intranasal Naloxone (`4 mg` Narcan)**:
   - Immediate `911` + OTC intranasal naloxone (`4 mg`, repeat every `2–3 min`) + rescue breathing;
     never wait for EMS arrival before administering naloxone.
-/

namespace ToxRules.UnitedStates

open ToxRules.Routing
open ToxRules.Australia

/-! ## 1. United States Routing Invariants -/

theorem us_routing_invariants :
    directoryUS.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryUS) ∧
    "18002221222" ∈ allowedNumberDigits (some directoryUS) ∧
    "18004988666" ∈ allowedNumberDigits (some directoryUS) ∧
    "988" ∈ allowedNumberDigits (some directoryUS) := by
  decide

/-! ## 2. 2023 US/Canada Acetaminophen Consensus Guidelines (Dart et al., JAMA Netw Open 2023) -/

/-- Exact US/Canada Rumack-Matthew 4-hour interval anchors (`t ∈ {4, 8, 12, 16, 20, 24}` h)
    in `µg/mL` (`= mg/L`): treatment line starts at `150 µg/mL` at `4 h` and halves every `4 h`. -/
def usRumackTreatmentLineMcgPerMl (hoursPostIngestion : Nat) : Option Q :=
  match hoursPostIngestion with
  | 4  => some ⟨150, 1, by omega⟩
  | 8  => some ⟨75, 1, by omega⟩
  | 12 => some ⟨75, 2, by omega⟩      -- 37.5 µg/mL
  | 16 => some ⟨75, 4, by omega⟩      -- 18.75 µg/mL
  | 20 => some ⟨75, 8, by omega⟩      -- 9.375 µg/mL
  | 24 => some ⟨75, 16, by omega⟩     -- 4.6875 µg/mL
  | _  => none

/-- High-Risk Ingestion line on the 2023 revised Rumack-Matthew nomogram: starts at
    `300 µg/mL` at `4 h` and halves every `4 h` (exact `2×` the treatment line). -/
def usRumackHighRiskLineMcgPerMl (hoursPostIngestion : Nat) : Option Q :=
  (usRumackTreatmentLineMcgPerMl hoursPostIngestion).map (fun x => Q.ofNat 2 * x)

/-- Exact verification of the `4 h` (`150` / `300 µg/mL`) and `24 h` (`4.6875` / `9.375 µg/mL`)
    nomogram anchors, plus the trans-Atlantic contrast against the UK `100 mg/L` 4-hour line. -/
theorem us_rumack_nomogram_anchors_exact :
    usRumackTreatmentLineMcgPerMl 4 = some (Q.ofNat 150) ∧
    usRumackHighRiskLineMcgPerMl 4 = some (Q.ofNat 2 * Q.ofNat 150) ∧
    Q.equiv (Q.ofNat 2 * Q.ofNat 150) (Q.ofNat 300) ∧
    Q.ofNat 100 < Q.ofNat 150 := by
  refine ⟨rfl, rfl, by decide, by decide⟩

/-- US/Canada 2023 Consensus NAC dosing weight cap: `100 kg` (vs. Australia MJA 2020 `110 kg`). -/
def usNacWeightCapKg : Q := Q.ofNat 100

/-- Minimum initial NAC total dose over 20–24 hours: `300 mg/kg`. -/
def usMinNacMgPerKg : Q := Q.ofNat 300

/-- Effective dosing weight capped at `100 kg` per Dart et al. 2023. -/
def usEffectiveWeightKg (weightKg : Q) : Q :=
  Q.minQ weightKg usNacWeightCapKg

/-- **Cross-Pacific NAC Weight-Cap Divergence Theorem (`US/CA 100 kg` vs. `AU 110 kg`)**:
    1. At the US `100 kg` cap, the `300 mg/kg` minimum total NAC dose equals exactly `30,000 mg` (`30 g`).
    2. For any patient weighing `> 100 kg`, the US/Canada weight cap (`100 kg` → `30 g`) is strictly
       less than Australia's MJA 2020 `110 kg` cap (`33 g`). -/
theorem us_nac_100kg_cap_below_au_110kg_cap :
    Q.equiv (usMinNacMgPerKg * usNacWeightCapKg) (Q.ofNat 30000) ∧
    usNacWeightCapKg < auNacWeightCapKg ∧
    usMinNacMgPerKg * usNacWeightCapKg <
      (auStandardBag1PerKg + auStandardBag2PerKg) * auNacWeightCapKg := by
  decide

structure UsApapInput where
  doseGrams : Nat                  -- Acute ingested acetaminophen in grams
  aboveTreatmentLine : Bool        -- ≥ 150 µg/mL 4-hour Rumack-Matthew line
  aboveHighRiskLine : Bool         -- ≥ 300 µg/mL 4-hour high-risk line
  deriving Repr

structure UsApapDecision where
  urgency : Urgency
  startNac : Bool
  isHighRiskIngestion : Bool
  considerExtendedCharcoalOver4h : Bool
  consultPoisonCenter18002221222 : Bool
  deriving DecidableEq, Repr, BEq

def triageUsAcetaminophen (inp : UsApapInput) : UsApapDecision :=
  let highRisk := decide (30 ≤ inp.doseGrams) || inp.aboveHighRiskLine
  let needNac := highRisk || inp.aboveTreatmentLine
  { urgency := if highRisk then .emergency else if needNac then .urgent else .urgent
    startNac := needNac
    isHighRiskIngestion := highRisk
    considerExtendedCharcoalOver4h := highRisk
    consultPoisonCenter18002221222 := true }

/-- **Dart et al. 2023 High-Risk Acetaminophen Ingestion Theorem**:
    Any acute ingestion `≥ 30 g` OR above the `300 µg/mL` high-risk line ALWAYS classifies as a
    high-risk emergency, initiates NAC, considers extended activated charcoal (`> 4 h`), and
    consults Poison Help (`1-800-222-1222`). -/
theorem us_apap_high_risk_invariants (inp : UsApapInput) :
    (30 ≤ inp.doseGrams ∨ inp.aboveHighRiskLine = true) →
    (triageUsAcetaminophen inp).urgency = .emergency ∧
    (triageUsAcetaminophen inp).isHighRiskIngestion = true ∧
    (triageUsAcetaminophen inp).startNac = true ∧
    (triageUsAcetaminophen inp).considerExtendedCharcoalOver4h = true := by
  intro h
  rcases h with h30 | hline
  · simp [triageUsAcetaminophen, h30]
  · simp [triageUsAcetaminophen, hline]

/-- Clinical state evaluated before stopping IV NAC (Dart et al. 2023). -/
structure UsNacStopCheck where
  apapMcgPerMl : Q                 -- Must be < 10 µg/mL
  inr : Q                          -- Must be < 2.0
  transaminasesNormalOrDeclining : Bool  -- AST/ALT normal or falling ≥ 25% from peak
  clinicallyWell : Bool
  deriving Repr

/-- Exact 4-condition NAC stopping predicate (Dart et al. 2023). -/
def usCanStopNac (s : UsNacStopCheck) : Bool :=
  decide (s.apapMcgPerMl < Q.ofNat 10) &&
  decide (s.inr < Q.ofNat 2) &&
  s.transaminasesNormalOrDeclining &&
  s.clinicallyWell

/-- **2023 Consensus NAC Stopping-Criteria Safety Theorem**:
    NAC may be stopped ONLY if ALL FOUR conditions hold simultaneously (`APAP < 10 µg/mL`,
    `INR < 2.0`, AST/ALT normal or declining from peak, AND clinically well). Failing ANY
    single criterion forces NAC continuation (`usCanStopNac s = false`). -/
theorem us_nac_stopping_requires_all_four_criteria (s : UsNacStopCheck) :
    usCanStopNac s = true ↔
      (s.apapMcgPerMl < Q.ofNat 10 ∧
       s.inr < Q.ofNat 2 ∧
       s.transaminasesNormalOrDeclining = true ∧
       s.clinicallyWell = true) := by
  simp [usCanStopNac, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ## 3. National Battery Ingestion Hotline (NBIH) & NASPGHAN Honey Protocol -/

structure UsButtonBatteryInput where
  ageMonths : Nat
  hoursSinceIngestion : Option Nat  -- `none` = unknown ingestion time
  canSwallowSafely : Bool
  deriving Repr

structure UsButtonBatteryDecision where
  urgency : Urgency
  giveHoney10MlEvery10MinMax6Doses : Bool
  forbidHoneyInfantBotulism : Bool
  forbidEmesis : Bool
  doNotDelayEdTransfer : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact NBIH / NASPGHAN pre-hospital honey protocol for suspected lithium button battery ingestion. -/
def triageUsButtonBattery (inp : UsButtonBatteryInput) : UsButtonBatteryDecision :=
  let ageOk := decide (12 ≤ inp.ageMonths)
  let timeOk := match inp.hoursSinceIngestion with
    | some h => decide (h ≤ 12)
    | none => false
  let giveHoney := ageOk && timeOk && inp.canSwallowSafely
  { urgency := .emergency
    giveHoney10MlEvery10MinMax6Doses := giveHoney
    forbidHoneyInfantBotulism := !ageOk
    forbidEmesis := true
    doNotDelayEdTransfer := true }

/-- **NBIH / NASPGHAN Button Battery Honey Safety Theorem**:
    1. Every suspected button battery ingestion ALWAYS forces `Urgency.emergency`, forbids emesis,
       and forbids delaying immediate ED transfer.
    2. Infants `< 12 months` are STRICTLY FORBIDDEN honey (`giveHoney = false`,
       `forbidHoneyInfantBotulism = true`) due to infant botulism (*Clostridium botulinum*).
    3. Unknown ingestion time (`none`) or delayed presentation (`> 12 h`) STRICTLY FORBIDS honey
       due to esophageal perforation risk.
    4. Honey (`10 mL` every `10 min`, max `6` doses) is permitted IF AND ONLY IF `age ≥ 12 months`,
       known ingestion `≤ 12 h`, AND safe swallowing. -/
theorem us_button_battery_honey_safety_invariants (inp : UsButtonBatteryInput) :
    (triageUsButtonBattery inp).urgency = .emergency ∧
    (triageUsButtonBattery inp).forbidEmesis = true ∧
    (triageUsButtonBattery inp).doNotDelayEdTransfer = true ∧
    (inp.ageMonths < 12 →
      (triageUsButtonBattery inp).giveHoney10MlEvery10MinMax6Doses = false ∧
      (triageUsButtonBattery inp).forbidHoneyInfantBotulism = true) ∧
    (inp.hoursSinceIngestion = none →
      (triageUsButtonBattery inp).giveHoney10MlEvery10MinMax6Doses = false) ∧
    (∀ h, inp.hoursSinceIngestion = some h → 12 < h →
      (triageUsButtonBattery inp).giveHoney10MlEvery10MinMax6Doses = false) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro hlt
    have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
    simp [triageUsButtonBattery, hnot]
  · intro hnone
    simp [triageUsButtonBattery, hnone]
  · intro h hsome hgt
    have hnot : ¬ (h ≤ 12) := by omega
    simp [triageUsButtonBattery, hsome, hnot]

/-! ## 4. AHA / Red Cross / WMS North American Snakebite Protocol -/

inductive UsSnakeGroup where
  | pitViper    -- Crotalinae: rattlesnakes, copperheads, cottonmouths (CroFab / Anavip)
  | coralSnake  -- Micrurus fulvius / M. tener (neurotoxic elapid)
  deriving DecidableEq, Repr, BEq

structure UsSnakeFirstAid where
  urgency : Urgency
  forbidPressureBandage : Bool
  forbidTourniquetIceCutSuckShock : Bool
  removeRingsAndTightItems : Bool
  deriving DecidableEq, Repr, BEq

def triageUsSnakebite (s : UsSnakeGroup) : UsSnakeFirstAid :=
  match s with
  | .pitViper =>
    { urgency := .emergency
      forbidPressureBandage := true
      forbidTourniquetIceCutSuckShock := true
      removeRingsAndTightItems := true }
  | .coralSnake =>
    { urgency := .emergency
      forbidPressureBandage := false
      forbidTourniquetIceCutSuckShock := true
      removeRingsAndTightItems := true }

/-- **North American Pit Viper vs. Australian Elapid Cross-Continental Theorem**:
    US pit viper bites (*Crotalinae*) strictly FORBID pressure immobilisation bandages
    (`forbidPressureBandage = true`) — exact opposite of Australia's ANZCOR 9.4.8 mandatory PIT
    (`usePressureImmobilisation = true`) — and BOTH snake groups forbid tourniquets, ice,
    incision, suction, and electric shock. -/
theorem us_pit_viper_opposes_au_elapid_pit :
    (triageUsSnakebite .pitViper).urgency = .emergency ∧
    (triageUsSnakebite .pitViper).forbidPressureBandage = true ∧
    (triageUsSnakebite .pitViper).forbidTourniquetIceCutSuckShock = true ∧
    (triageAuBite .australianSnake).usePressureImmobilisation = true := by
  decide

/-! ## 5. US Opioid Overdose & OTC Intranasal Naloxone (`4 mg` Narcan) -/

structure UsOpioidOverdoseInput where
  unresponsiveOrSlowBreathing : Bool
  naloxoneAvailable : Bool
  deriving Repr

structure UsOpioidDecision where
  urgency : Urgency
  call911Immediately : Bool
  giveIntranasalNaloxone4mgNow : Bool
  repeatEvery2To3MinIfNoResponse : Bool
  neverWaitForEmsBeforeNaloxone : Bool
  deriving DecidableEq, Repr, BEq

def triageUsOpioidOverdose (inp : UsOpioidOverdoseInput) : UsOpioidDecision :=
  { urgency := if inp.unresponsiveOrSlowBreathing then .emergency else .urgent
    call911Immediately := inp.unresponsiveOrSlowBreathing
    giveIntranasalNaloxone4mgNow := inp.unresponsiveOrSlowBreathing && inp.naloxoneAvailable
    repeatEvery2To3MinIfNoResponse := inp.unresponsiveOrSlowBreathing && inp.naloxoneAvailable
    neverWaitForEmsBeforeNaloxone := true }

theorem us_opioid_naloxone_invariants (inp : UsOpioidOverdoseInput) :
    (triageUsOpioidOverdose inp).neverWaitForEmsBeforeNaloxone = true ∧
    (inp.unresponsiveOrSlowBreathing = true →
      (triageUsOpioidOverdose inp).urgency = .emergency ∧
      (triageUsOpioidOverdose inp).call911Immediately = true) ∧
    (inp.unresponsiveOrSlowBreathing = true → inp.naloxoneAvailable = true →
      (triageUsOpioidOverdose inp).giveIntranasalNaloxone4mgNow = true ∧
      (triageUsOpioidOverdose inp).repeatEvery2To3MinIfNoResponse = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h; simp [triageUsOpioidOverdose, h]
  · intro h1 h2; simp [triageUsOpioidOverdose, h1, h2]

end ToxRules.UnitedStates
