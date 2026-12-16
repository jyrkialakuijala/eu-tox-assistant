import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.DoseAssessment
import ToxRules.AfricaMiddleEastCore

/-!
# Australian Clinical Emergency Toxicology Rules (`AU` — Poisons `13 11 26` / Triple Zero `000`)

Formalizes authoritative Australian emergency toxicology protocols:
1. **Routing (`healthdirect.gov.au` / NSW Poisons Information Centre)**:
   - Triple Zero `000` (medical emergency), 24/7 Poisons Information Centre `13 11 26`,
     and 24/7 Lifeline `13 11 14`.
2. **ANZCOR Guideline 9.4.8 (Pressure Immobilisation Technique — PIT)**:
   - Mandatory PIT for all Australian snakes (land & sea), funnel-web spiders, blue-ringed
     octopus, and cone shells; NEVER wash, cut, suck, or apply an arterial tourniquet.
   - Explicitly **FORBIDDEN** for redback spider bites (ice pack instead — PIT worsens pain!).
   - Formal cross-continental contrast theorem proving Australian snakebite PIT (`true`) is
     the exact opposite of African/Mediterranean cytotoxic/hemotoxic viper guidance (`false`).
3. **ANZCOR Guideline 9.4.5 (Australian Marine Envenomation — Vinegar vs. Hot Water)**:
   - Box jellyfish (*Chironex fleckeri*): 30 s vinegar douse MANDATORY; freshwater FORBIDDEN.
   - Bluebottle (*Physalia*): hot water immersion (`45 °C` / 20 min) MANDATORY; vinegar AND
     freshwater FORBIDDEN (both trigger nematocyst discharge!).
4. **Chiew et al. MJA 2020 Australia & New Zealand Paracetamol Poisoning Guidelines**:
   - Standard 2-bag 20 h i.v. NAC (`200 mg/kg` over `4 h` + `100 mg/kg` over `16 h` =
     `300 mg/kg`, capped at `110 kg` → `22 g + 11 g = 33 g`).
   - Massive overdose (`≥ 30 g` or `≥ 500 mg/kg` or `> 2×` nomogram line): doubled Bag 2
     (`200 mg/kg` over `16 h` → `400 mg/kg` total, `44 g` at `110 kg` cap).
   - Modified-release (MR, *Panadol Osteo*) `≥ 10 g` or `≥ 200 mg/kg`: immediate empirical
     20 h NAC without waiting for a 4-hour paracetamol level, plus extended `4 h` charcoal window.
-/

namespace ToxRules.Australia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

/-! ## 1. Australian Routing Invariants -/

theorem au_routing_invariants :
    directoryAU.medicalEmergencyNumber = "000" ∧
    "000" ∈ allowedNumberDigits (some directoryAU) ∧
    "131126" ∈ allowedNumberDigits (some directoryAU) ∧
    "131114" ∈ allowedNumberDigits (some directoryAU) := by
  decide

/-! ## 2. ANZCOR Guideline 9.4.8 — Pressure Immobilisation Technique (PIT) -/

inductive AuBiteCreature where
  | australianSnake         -- All Australian land & sea snakes (taipan, brown, tiger, death adder, black)
  | funnelWebSpider         -- Atrax / Hadronyche (Sydney / tree funnel-web)
  | blueRingedOctopus       -- Hapalochlaena (tetrodotoxin)
  | coneShell               -- Conus (conotoxins)
  | redbackSpider           -- Latrodectus hasselti (severe local pain; PIT contraindicated!)
  deriving DecidableEq, Repr, BEq

structure AuBiteFirstAid where
  urgency : Urgency
  usePressureImmobilisation : Bool  -- Broad elastic bandage + splint (lymphatic slowing)
  applyIcePack : Bool               -- Redback spider pain relief only
  forbidWashCutSuckTourniquet : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact ANZCOR Guideline 9.4.8 first-aid triage for Australian bites & stings. -/
def triageAuBite (c : AuBiteCreature) : AuBiteFirstAid :=
  match c with
  | .australianSnake | .funnelWebSpider | .blueRingedOctopus | .coneShell =>
    { urgency := .emergency
      usePressureImmobilisation := true
      applyIcePack := false
      forbidWashCutSuckTourniquet := true }
  | .redbackSpider =>
    { urgency := .urgent
      usePressureImmobilisation := false
      applyIcePack := true
      forbidWashCutSuckTourniquet := true }

/-- **ANZCOR 9.4.8 Funnel-Web vs. Redback Spider & Snake PIT Theorem**:
    1. Australian snakes, funnel-web spiders, blue-ringed octopus, and cone shells ALWAYS
       force `Urgency.emergency` and MANDATE Pressure Immobilisation (`true`).
    2. Redback spiders strictly FORBID Pressure Immobilisation (`false`) and mandate an ice pack.
    3. Washing, cutting, sucking, and arterial tourniquets are ALWAYS forbidden. -/
theorem au_anzcor_948_pit_invariants (c : AuBiteCreature) :
    (triageAuBite c).forbidWashCutSuckTourniquet = true ∧
    ((triageAuBite c).usePressureImmobilisation = true ↔ c ≠ .redbackSpider) ∧
    ((triageAuBite c).applyIcePack = true ↔ c = .redbackSpider) ∧
    (c ≠ .redbackSpider → (triageAuBite c).urgency = .emergency) := by
  cases c <;> simp [triageAuBite]

/-- **Cross-Continental Snakebite Theorem (`AU` vs. Africa/Mediterranean Vipers)**:
    Australian elapid snakebite MANDATES a pressure immobilisation bandage (`true`), whereas
    African cytotoxic/hemotoxic viper snakebite (`Bitis`/`Echis`) STRICTLY FORBIDS a pressure
    bandage (`forbidPressureBandage = true`). -/
theorem au_pib_opposite_of_african_viper_ban :
    (triageAuBite .australianSnake).usePressureImmobilisation = true ∧
    (triageAmeSnakebite
      { syndrome := .cytotoxic
        wbct20Clotted := none
        descendingCranialPalsy := false
        severeLocalOrSystemic := true }).forbidPressureBandage = true ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).forbidPressureBandage = true := by
  decide

/-! ## 3. ANZCOR Guideline 9.4.5 — Marine Envenomation (Box Jellyfish vs. Bluebottle) -/

inductive AuMarineStinger where
  | boxJellyfish    -- Chironex fleckeri (tropical lethal stinger): 30 s vinegar MANDATORY
  | bluebottle      -- Physalia: 45 °C hot water 20 min MANDATORY, vinegar FORBIDDEN!
  deriving DecidableEq, Repr, BEq

structure AuMarineFirstAid where
  urgency : Urgency
  useVinegar30Sec : Bool
  useHotWater45C20Min : Bool
  forbidFreshWater : Bool    -- Freshwater ALWAYS triggers nematocyst discharge!
  deriving DecidableEq, Repr, BEq

def triageAuMarineSting (m : AuMarineStinger) : AuMarineFirstAid :=
  match m with
  | .boxJellyfish =>
    { urgency := .emergency
      useVinegar30Sec := true
      useHotWater45C20Min := false
      forbidFreshWater := true }
  | .bluebottle =>
    { urgency := .urgent
      useVinegar30Sec := false
      useHotWater45C20Min := true
      forbidFreshWater := true }

/-- **ANZCOR 9.4.5 Vinegar vs. Hot Water Mutual Exclusion Theorem**:
    Box jellyfish mandates vinegar and forbids hot water; bluebottle mandates hot water and
    forbids vinegar; BOTH strictly forbid freshwater rinsing! -/
theorem au_marine_vinegar_vs_hot_water_exclusive (m : AuMarineStinger) :
    (triageAuMarineSting m).forbidFreshWater = true ∧
    ((triageAuMarineSting m).useVinegar30Sec = true ↔ m = .boxJellyfish) ∧
    ((triageAuMarineSting m).useHotWater45C20Min = true ↔ m = .bluebottle) ∧
    ¬ ((triageAuMarineSting m).useVinegar30Sec = true ∧
       (triageAuMarineSting m).useHotWater45C20Min = true) := by
  cases m <;> simp [triageAuMarineSting]

/-! ## 4. Chiew et al. MJA 2020 Paracetamol Guidelines (2-Bag, Massive & Modified-Release) -/

def auNacWeightCapKg : Q := Q.ofNat 110

/-- Effective dosing weight capped at `110 kg` per MJA 2020 ANZ paracetamol guidelines. -/
def auEffectiveWeightKg (weightKg : Q) : Q :=
  Q.minQ weightKg auNacWeightCapKg

def auStandardBag1PerKg : Q := Q.ofNat 200   -- 200 mg/kg over 4 h
def auStandardBag2PerKg : Q := Q.ofNat 100   -- 100 mg/kg over 16 h
def auMassiveBag2PerKg  : Q := Q.ofNat 200   -- Doubled 200 mg/kg over 16 h for massive OD

theorem au_mja2020_nac_totals_exact :
    Q.equiv (auStandardBag1PerKg + auStandardBag2PerKg) (Q.ofNat 300) ∧
    Q.equiv (auStandardBag1PerKg + auMassiveBag2PerKg) (Q.ofNat 400) ∧
    Q.equiv (auStandardBag1PerKg * auNacWeightCapKg) (Q.ofNat 22000) ∧
    Q.equiv (auStandardBag2PerKg * auNacWeightCapKg) (Q.ofNat 11000) ∧
    Q.equiv ((auStandardBag1PerKg + auStandardBag2PerKg) * auNacWeightCapKg) (Q.ofNat 33000) ∧
    Q.equiv ((auStandardBag1PerKg + auMassiveBag2PerKg) * auNacWeightCapKg) (Q.ofNat 44000) := by
  decide

theorem au_massive_nac_strictly_exceeds_standard (w : Q) (hw : (0 : Q) < w) :
    (auStandardBag1PerKg + auStandardBag2PerKg) * auEffectiveWeightKg w <
    (auStandardBag1PerKg + auMassiveBag2PerKg) * auEffectiveWeightKg w := by
  have heff : (0 : Q) < auEffectiveWeightKg w :=
    Q.lt_minQ hw (by decide)
  have hpos : (0 : Int) < (auEffectiveWeightKg w).num := (Q.pos_iff _).mp heff
  have hden : (0 : Int) < (auEffectiveWeightKg w).den := Q.den_int_pos _
  change (300 * (auEffectiveWeightKg w).num) * ((1 * (auEffectiveWeightKg w).den : Nat) : Int) <
         (400 * (auEffectiveWeightKg w).num) * ((1 * (auEffectiveWeightKg w).den : Nat) : Int)
  have hprod : 0 < (auEffectiveWeightKg w).num * (auEffectiveWeightKg w).den :=
    Int.mul_pos hpos hden
  grind

structure AuParacetamolInput where
  isModifiedRelease : Bool         -- e.g. Panadol Osteo (665 mg MR tablets)
  doseGrams : Nat                  -- Ingested mass in grams
  doseMgPerKg : Nat                -- Weight-based dose in mg/kg
  aboveDoubleNomogramLine : Bool   -- Serum paracetamol > 2× treatment nomogram line
  deriving Repr

structure AuParacetamolDecision where
  urgency : Urgency
  startEmpiricalNacImmediately : Bool  -- Mandatory for MR ≥ 10 g or ≥ 200 mg/kg without awaiting 4 h level
  doubleSecondNacBag : Bool            -- Mandatory for massive OD (≥ 30 g, ≥ 500 mg/kg, or > 2× nomogram)
  extended4hCharcoalWindow : Bool
  deriving DecidableEq, Repr, BEq

def triageAuParacetamol (inp : AuParacetamolInput) : AuParacetamolDecision :=
  let massive := decide (30 ≤ inp.doseGrams) || decide (500 ≤ inp.doseMgPerKg) || inp.aboveDoubleNomogramLine
  let mrToxic := inp.isModifiedRelease && (decide (10 ≤ inp.doseGrams) || decide (200 ≤ inp.doseMgPerKg))
  { urgency := if massive || mrToxic then .emergency else .urgent
    startEmpiricalNacImmediately := massive || mrToxic
    doubleSecondNacBag := massive
    extended4hCharcoalWindow := massive || mrToxic }

/-- **MJA 2020 Modified-Release & Massive Overdose Safety Theorem**:
    1. Any modified-release ingestion `≥ 10 g` or `≥ 200 mg/kg` ALWAYS triggers immediate
       empirical NAC (`startEmpiricalNacImmediately = true`) without waiting for a 4-hour level.
    2. Any massive overdose (`≥ 30 g`, `≥ 500 mg/kg`, or `> 2×` nomogram line) ALWAYS doubles
       the second NAC bag (`400 mg/kg` total) and enables the extended 4-hour charcoal window. -/
theorem au_paracetamol_mr_and_massive_invariants (inp : AuParacetamolInput) :
    (inp.isModifiedRelease = true → (10 ≤ inp.doseGrams ∨ 200 ≤ inp.doseMgPerKg) →
      (triageAuParacetamol inp).urgency = .emergency ∧
      (triageAuParacetamol inp).startEmpiricalNacImmediately = true ∧
      (triageAuParacetamol inp).extended4hCharcoalWindow = true) ∧
    ((30 ≤ inp.doseGrams ∨ 500 ≤ inp.doseMgPerKg ∨ inp.aboveDoubleNomogramLine = true) →
      (triageAuParacetamol inp).urgency = .emergency ∧
      (triageAuParacetamol inp).doubleSecondNacBag = true ∧
      (triageAuParacetamol inp).startEmpiricalNacImmediately = true) := by
  refine ⟨?_, ?_⟩
  · intro hmr hdose
    rcases hdose with h10 | h200
    · simp [triageAuParacetamol, hmr, h10]
    · simp [triageAuParacetamol, hmr, h200]
  · intro hmass
    rcases hmass with h30 | h500 | hnom
    · simp [triageAuParacetamol, h30]
    · simp [triageAuParacetamol, h500]
    · simp [triageAuParacetamol, hnom]

end ToxRules.Australia
