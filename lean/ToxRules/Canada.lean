import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.UnitedStates

/-!
# Canadian Clinical Emergency Toxicology Rules (`CA` — `911` / `1-844-POISON-X` / CAPQ)

Formalizes authoritative Canadian emergency toxicology protocols:
1. **Routing (Health Canada `canada.ca` / CAPCC / CAPQ `infopoison.ca` / `988.ca`)**:
   - Emergency Services **`911`**
   - Pan-Canadian 24/7 Toll-Free Poison Control **`1-844-764-7669`** (`1-844-POISON-X`)
   - Dedicated Québec 24/7 Poison Control (*Centre antipoison du Québec* — CAPQ): **`1-800-463-5060`**
   - Bilingual 24/7 Suicide Crisis Helpline **`988`**
2. **Exact Total Partition of All 13 Canadian Provinces & Territories**:
   - Routes all 10 provinces + 3 territories deterministically across Canada's 5 regional poison
     centres (`BC DPIC`, `PADIS`, `Ontario Poison Centre`, `IWK Atlantic Canada`, `CAPQ Québec`)
     plus the explicit **Nunavut Local Health Centre** routing rule (excluding Nunavut and Québec
     from `1-844-764-7669`).
3. **SI (`µmol/L`) vs. US (`µg/mL`) Acetaminophen Unit-Safety Theorem** (Ontario Poison Centre /
   Dart et al. 2023):
   - Exact rational conversion using acetaminophen molar mass `151.16 g/mol`:
     `150 µg/mL ≈ 993 µmol/L` (Canadian `1000 µmol/L` 4 h line),
     `300 µg/mL ≈ 1986 µmol/L` (Canadian `2000 µmol/L` high-risk line),
     `10 µg/mL ≈ 66 µmol/L` (Ontario Poison Centre `< 66 µmol/L` NAC stopping criterion).
   - Proves formally that confusing Canadian SI `µmol/L` with US `µg/mL` causes catastrophic
     classification errors in BOTH directions (including fatal false-negative missed toxicity!).
4. **Toxic Alcohol (Methanol / Ethylene Glycol) Fomepizole & Hemodialysis Protocol**:
   - Loading `15 mg/kg` IV, maintenance `10 mg/kg` q12h (first 48 h), auto-induction step-up to
     `15 mg/kg` q12h after 48 h, and mandatory urgent hemodialysis escalation for acidosis, visual
     toxicity, or acute kidney injury.
-/

namespace ToxRules.Canada

open ToxRules.Routing
open ToxRules.UnitedStates

/-! ## 1. Canadian Routing Invariants -/

theorem ca_routing_invariants :
    directoryCA.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryCA) ∧
    "18447647669" ∈ allowedNumberDigits (some directoryCA) ∧
    "18004635060" ∈ allowedNumberDigits (some directoryCA) ∧
    "988" ∈ allowedNumberDigits (some directoryCA) := by
  decide

/-! ## 2. Exact Partition of All 13 Canadian Provinces & Territories -/

inductive CanadaProvinceTerritory where
  | bc   -- British Columbia
  | yt   -- Yukon
  | ab   -- Alberta
  | sk   -- Saskatchewan
  | nt   -- Northwest Territories
  | mb   -- Manitoba
  | on_  -- Ontario
  | qc   -- Québec
  | nb   -- New Brunswick
  | ns   -- Nova Scotia
  | pe   -- Prince Edward Island
  | nl   -- Newfoundland and Labrador
  | nu   -- Nunavut
  deriving DecidableEq, Repr, BEq

inductive CanadaPoisonService where
  | bcDpic                   -- BC Drug and Poison Information Centre (1-844-764-7669)
  | albertaPadis             -- Alberta PADIS (1-844-764-7669)
  | ontarioPoisonCentre      -- Ontario Poison Centre (ON & MB; 1-844-764-7669)
  | iwkAtlantic              -- IWK Atlantic Canada Poison Centre (NS, PE, NL, NB; 1-844-764-7669)
  | quebecCapq               -- Centre antipoison du Québec (1-800-463-5060)
  | nunavutLocalHealthCentre -- Nunavut local community health centre (NOT 1-844-764-7669)
  deriving DecidableEq, Repr, BEq

def routeCanadaProvince (p : CanadaProvinceTerritory) : CanadaPoisonService :=
  match p with
  | .bc | .yt => .bcDpic
  | .ab | .sk | .nt => .albertaPadis
  | .on_ | .mb => .ontarioPoisonCentre
  | .nb | .ns | .pe | .nl => .iwkAtlantic
  | .qc => .quebecCapq
  | .nu => .nunavutLocalHealthCentre

def canadaServiceDialDigits (s : CanadaPoisonService) : Option String :=
  match s with
  | .bcDpic | .albertaPadis | .ontarioPoisonCentre | .iwkAtlantic => some "18447647669"
  | .quebecCapq => some "18004635060"
  | .nunavutLocalHealthCentre => none

/-- **Total 13-Province/Territory Canadian Routing Theorem**:
    1. Québec (`qc`) routes exclusively to CAPQ (`1-800-463-5060`), NEVER `1-844-764-7669`.
    2. Nunavut (`nu`) routes to local community health centres (`none`), NEVER `1-844-764-7669`.
    3. Every other province/territory (11 of 13) routes directly via pan-Canadian `1-844-764-7669`. -/
theorem ca_all_13_provinces_territories_partition_sound (p : CanadaProvinceTerritory) :
    (canadaServiceDialDigits (routeCanadaProvince p) = some "18004635060" ↔ p = .qc) ∧
    (canadaServiceDialDigits (routeCanadaProvince p) = none ↔ p = .nu) ∧
    (canadaServiceDialDigits (routeCanadaProvince p) = some "18447647669" ↔ (p ≠ .qc ∧ p ≠ .nu)) := by
  cases p <;> simp [routeCanadaProvince, canadaServiceDialDigits]

/-! ## 3. Canadian SI (`µmol/L`) vs. US (`µg/mL`) Acetaminophen Unit-Safety Theorem -/

/-- Exact rational conversion of acetaminophen concentration from US mass units (`µg/mL` = `mg/L`)
    to Canadian SI molar units (`µmol/L`) using molar mass `151.16 g/mol`:
    `c_µmol/L = c_µg/mL × (100000 / 15116)`. -/
def apapMcgPerMlToUmolPerL (cMcgPerMl : Q) : Q :=
  cMcgPerMl * ⟨100000, 15116, by omega⟩

/-- Canadian 4-hour standard treatment threshold (`993 µmol/L`, rounded clinically to `1000 µmol/L`),
    high-risk threshold (`1986 µmol/L`, rounded to `2000 µmol/L`), and Ontario Poison Centre NAC
    stopping threshold (`66 µmol/L`). -/
def caApap4hTreatmentUmolPerL : Q := Q.ofNat 993
def caApap4hHighRiskUmolPerL  : Q := Q.ofNat 1986
def caApapStopUmolPerL        : Q := Q.ofNat 66

/-- **Exact SI-to-US Anchor Consistency Theorem**:
    Using exact rational arithmetic (`MW = 151.16 g/mol`):
    - US `150 µg/mL` lies strictly in `(992, 993) µmol/L`
    - US `300 µg/mL` lies strictly in `(1984, 1985) µmol/L`
    - US `10 µg/mL` lies strictly in `(66, 67) µmol/L` -/
theorem ca_si_apap_anchors_match_us_thresholds :
    (Q.ofNat 992 < apapMcgPerMlToUmolPerL (Q.ofNat 150) ∧
     apapMcgPerMlToUmolPerL (Q.ofNat 150) < Q.ofNat 993) ∧
    (Q.ofNat 1984 < apapMcgPerMlToUmolPerL (Q.ofNat 300) ∧
     apapMcgPerMlToUmolPerL (Q.ofNat 300) < Q.ofNat 1985) ∧
    (Q.ofNat 66 < apapMcgPerMlToUmolPerL (Q.ofNat 10) ∧
     apapMcgPerMlToUmolPerL (Q.ofNat 10) < Q.ofNat 67) := by
  decide

def needs4hNacUS (cMcgPerMl : Q) : Bool := decide (Q.ofNat 150 ≤ cMcgPerMl)
def needs4hNacCA (cUmolPerL : Q) : Bool := decide (caApap4hTreatmentUmolPerL ≤ cUmolPerL)
def apapBelowStopUS (cMcgPerMl : Q) : Bool := decide (cMcgPerMl < Q.ofNat 10)
def apapBelowStopCA (cUmolPerL : Q) : Bool := decide (cUmolPerL < caApapStopUmolPerL)

/-- **Bidirectional US/Canada Acetaminophen Unit-Confusion Hazard Theorem**:
    Reading a numeric lab value with the wrong unit (`µmol/L` vs. `µg/mL`) flips clinical decisions
    in BOTH directions:
    1. A safe Canadian `200 µmol/L` (`≈ 30.2 µg/mL`) misread as US `200 µg/mL` causes a
       false-positive NAC start (`needs4hNacCA 200 = false`, `needs4hNacUS 200 = true`).
    2. A TOXIC US `200 µg/mL` (`≈ 1323 µmol/L`, well above `993 µmol/L`) misread as Canadian
       `200 µmol/L` causes a **fatal false-negative missed overdose**!
    3. A safe Canadian NAC stopping value `50 µmol/L` (`< 66 µmol/L`) misread as US `50 µg/mL`
       falsely fails the `< 10 µg/mL` stopping threshold. -/
theorem ca_us_unit_confusion_causes_opposite_errors :
    (needs4hNacCA (Q.ofNat 200) = false ∧ needs4hNacUS (Q.ofNat 200) = true) ∧
    (needs4hNacCA (apapMcgPerMlToUmolPerL (Q.ofNat 200)) = true ∧
     needs4hNacCA (Q.ofNat 200) = false) ∧
    (apapBelowStopCA (Q.ofNat 50) = true ∧ apapBelowStopUS (Q.ofNat 50) = false) := by
  decide

/-! ## 4. Toxic Alcohol (Methanol / Ethylene Glycol) Fomepizole & Hemodialysis Protocol -/

structure CaToxicAlcoholInput where
  suspectedMethanolOrEthyleneGlycol : Bool
  hoursOnFomepizole : Nat
  severeAcidosisOrVisualOrAki : Bool
  deriving Repr

structure CaToxicAlcoholDecision where
  urgency : Urgency
  fomepizoleDoseMgPerKg : Nat       -- 15 mg/kg load, 10 mg/kg q12h (≤ 48 h), 15 mg/kg q12h (> 48 h)
  urgentHemodialysisIndicated : Bool
  deriving DecidableEq, Repr, BEq

def triageCaToxicAlcohol (inp : CaToxicAlcoholInput) : CaToxicAlcoholDecision :=
  let dose :=
    if !inp.suspectedMethanolOrEthyleneGlycol then 0
    else if inp.hoursOnFomepizole == 0 then 15
    else if inp.hoursOnFomepizole ≤ 48 then 10
    else 15
  { urgency := if inp.suspectedMethanolOrEthyleneGlycol then .emergency else .urgent
    fomepizoleDoseMgPerKg := dose
    urgentHemodialysisIndicated :=
      inp.suspectedMethanolOrEthyleneGlycol && inp.severeAcidosisOrVisualOrAki }

/-- **Canadian Toxic Alcohol Fomepizole Auto-Induction & Hemodialysis Theorem**:
    1. Suspected methanol or ethylene glycol poisoning ALWAYS forces `Urgency.emergency`.
    2. Fomepizole dosing is `15 mg/kg` load (`t = 0`), `10 mg/kg` maintenance (`1..48 h`),
       and steps back up to `15 mg/kg` after `48 h` due to CYP auto-induction.
    3. Severe acidosis, visual toxicity, or acute kidney injury ALWAYS triggers urgent hemodialysis. -/
theorem ca_toxic_alcohol_fomepizole_invariants (inp : CaToxicAlcoholInput) :
    (inp.suspectedMethanolOrEthyleneGlycol = true →
      (triageCaToxicAlcohol inp).urgency = .emergency) ∧
    (inp.suspectedMethanolOrEthyleneGlycol = true → inp.hoursOnFomepizole = 0 →
      (triageCaToxicAlcohol inp).fomepizoleDoseMgPerKg = 15) ∧
    (inp.suspectedMethanolOrEthyleneGlycol = true → 0 < inp.hoursOnFomepizole → inp.hoursOnFomepizole ≤ 48 →
      (triageCaToxicAlcohol inp).fomepizoleDoseMgPerKg = 10) ∧
    (inp.suspectedMethanolOrEthyleneGlycol = true → 48 < inp.hoursOnFomepizole →
      (triageCaToxicAlcohol inp).fomepizoleDoseMgPerKg = 15) ∧
    (inp.suspectedMethanolOrEthyleneGlycol = true → inp.severeAcidosisOrVisualOrAki = true →
      (triageCaToxicAlcohol inp).urgentHemodialysisIndicated = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [triageCaToxicAlcohol, h]
  · intro h1 h2; simp [triageCaToxicAlcohol, h1, h2]
  · intro h1 h2 h3
    have hne : (inp.hoursOnFomepizole == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    simp [triageCaToxicAlcohol, h1, hne, h3]
  · intro h1 h2
    have hne : (inp.hoursOnFomepizole == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    have hnot : ¬ (inp.hoursOnFomepizole ≤ 48) := by omega
    simp [triageCaToxicAlcohol, h1, hne, hnot]
  · intro h1 h2; simp [triageCaToxicAlcohol, h1, h2]

end ToxRules.Canada
