import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.Australia

/-!
# Japanese Clinical Emergency Toxicology Rules (`JP` — JPIC Osaka/Tsukuba & Ambulance `119`)

Formalizes authoritative Japanese clinical emergency toxicology rules (Japan Poison Information
Center `j-poison-ic.jp` / MHLW / Japanese Society for Clinical Toxicology):
1. **Routing**: Ambulance/Fire `119` (`110` is Police!), JPIC Osaka 24/7 (`072-727-2499`),
   JPIC Tsukuba limited-hours 09:00–21:00 (`029-852-9999`), and 24/7 Tobacco Recorded Line
   (`072-726-9922`).
2. **Fugu / Tetrodotoxin (*Takifugu* pufferfish)**:
   - Heat-stable voltage-gated sodium-channel blocker (cooking NEVER destroys TTX);
   - NO specific antidote; mandatory immediate airway & ventilatory support; lay emesis banned.
3. **Japanese Pit Vipers (*Mamushi* *Gloydius blomhoffii* & *Habu* *Protobothrops flavoviridis*)**:
   - Hemorrhagic/necrotizing venom (HR-1) → rhabdomyolysis/AKI risk;
   - Strictly FORBIDS pressure-immobilisation bandages (formally contrasted with Australia's
     mandatory elapid PIT inside APAC!), tourniquets, incisions, and suction.
4. **JPIC Paediatric Tobacco & Liquid Nicotine Ingestion**:
   - Cigarette-soaked water (beverage can / ashtray) or liquid nicotine → immediate emergency;
   - Dry tobacco ingestion → **NEVER give water or milk to flush** (liquid leaches nicotine!).
5. **Japanese (`ja`) Clause-Bounded Negation Safety (`mada` = *まだ* "still")** — 67th language!
-/

namespace ToxRules.Japan

open ToxRules.Routing
open ToxRules.Australia

/-! ## 1. Japanese Routing Invariants -/

theorem jp_routing_invariants :
    directoryJP.medicalEmergencyNumber = "119" ∧
    "119" ∈ allowedNumberDigits (some directoryJP) ∧
    "0727272499" ∈ allowedNumberDigits (some directoryJP) ∧
    "0298529999" ∈ allowedNumberDigits (some directoryJP) ∧
    "0727269922" ∈ allowedNumberDigits (some directoryJP) ∧
    "110" ∉ allowedNumberDigits (some directoryJP) := by
  decide

/-! ## 2. Fugu / Tetrodotoxin (TTX) Emergency Protocol -/

structure FuguTtxGuidance where
  urgency : Urgency
  cookingDestroysToxin : Bool             -- ALWAYS false (TTX is heat-stable!)
  specificAntidoteExists : Bool           -- ALWAYS false (purely supportive/ventilatory!)
  immediateAirwayVentilationPrep : Bool   -- ALWAYS true (rapid flaccid respiratory paralysis)
  allowLayEmesis : Bool                   -- ALWAYS false (rapid bulbar palsy → aspiration!)
  deriving DecidableEq, Repr, BEq

def triageFuguTtx : FuguTtxGuidance :=
  { urgency := .emergency
    cookingDestroysToxin := false
    specificAntidoteExists := false
    immediateAirwayVentilationPrep := true
    allowLayEmesis := false }

theorem jp_fugu_ttx_invariants :
    triageFuguTtx.urgency = .emergency ∧
    triageFuguTtx.cookingDestroysToxin = false ∧
    triageFuguTtx.specificAntidoteExists = false ∧
    triageFuguTtx.immediateAirwayVentilationPrep = true ∧
    triageFuguTtx.allowLayEmesis = false := by
  decide

/-! ## 3. Japanese Pit Vipers (*Mamushi* & *Habu*) vs. Australian Elapids -/

inductive JpPitViper where
  | mamushi  -- Gloydius blomhoffii (mainland Japan)
  | habu     -- Protobothrops flavoviridis (Amami / Ryukyu / Okinawa)
  deriving DecidableEq, Repr, BEq

structure JpViperGuidance where
  urgency : Urgency
  forbidPressureBandage : Bool       -- Hemorrhagic/necrotizing venom (HR-1): NO PIB!
  forbidTourniquetCutSuction : Bool
  hospitalAntivenomEvaluation : Bool
  monitorRhabdomyolysisAndAki : Bool
  deriving DecidableEq, Repr, BEq

def triageJpPitViper (v : JpPitViper) : JpViperGuidance :=
  match v with
  | .mamushi | .habu =>
    { urgency := .emergency
      forbidPressureBandage := true
      forbidTourniquetCutSuction := true
      hospitalAntivenomEvaluation := true
      monitorRhabdomyolysisAndAki := true }

/-- **Intra-APAC Snakebite Policy Divergence Theorem (`JP` Pit Vipers vs. `AU` Elapids)**:
    Even within Asia-Pacific, Japanese *Mamushi*/*Habu* pit vipers strictly FORBID pressure
    bandages (`forbidPressureBandage = true`), whereas Australian elapids MANDATE Pressure
    Immobilisation (`usePressureImmobilisation = true`)! -/
theorem jp_pit_viper_opposes_au_elapid_pit (v : JpPitViper) :
    (triageJpPitViper v).urgency = .emergency ∧
    (triageJpPitViper v).forbidPressureBandage = true ∧
    (triageJpPitViper v).forbidTourniquetCutSuction = true ∧
    (triageAuBite .australianSnake).usePressureImmobilisation = true := by
  cases v <;> decide

/-! ## 4. JPIC Paediatric Tobacco / Cigarette-Water Ingestion Rule -/

inductive JpTobaccoForm where
  | dryTobaccoSmallPiece        -- Small dry nibble: do NOT flush with water/milk!
  | cigaretteSoakedLiquid       -- Cigarette butt in drink can/ashtray or e-liquid: rapid absorption!
  deriving DecidableEq, Repr, BEq

structure JpTobaccoGuidance where
  urgency : Urgency
  forbidWaterOrMilkFlush : Bool  -- Water/milk accelerates nicotine leaching from dry tobacco!
  immediateHospitalReferral : Bool
  deriving DecidableEq, Repr, BEq

def triageJpTobacco (form : JpTobaccoForm) (symptomatic : Bool) : JpTobaccoGuidance :=
  match form with
  | .cigaretteSoakedLiquid =>
    { urgency := .emergency
      forbidWaterOrMilkFlush := true
      immediateHospitalReferral := true }
  | .dryTobaccoSmallPiece =>
    { urgency := if symptomatic then .emergency else .urgent
      forbidWaterOrMilkFlush := true
      immediateHospitalReferral := symptomatic }

theorem jp_tobacco_ingestion_invariants (form : JpTobaccoForm) (symp : Bool) :
    (triageJpTobacco form symp).forbidWaterOrMilkFlush = true ∧
    (form = .cigaretteSoakedLiquid →
      (triageJpTobacco form symp).urgency = .emergency ∧
      (triageJpTobacco form symp).immediateHospitalReferral = true) := by
  cases form <;> cases symp <;> decide

/-! ## 5. Japanese (`ja`) Clause-Bounded Negation Safety (`mada` = *まだ* "still") -/

def japaneseNegators : List String :=
  [ "iie", "nai", "janai", "dewanai", "masen", "arimasen", "zaru", "nashi" ]

def checkJapaneseNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ japaneseNegators then some token else none
  else none

def japaneseNegatorInClause (prefixTokens : List String) : Option String :=
  match checkJapaneseNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkJapaneseNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkJapaneseNegatorAt prefixTokens 3

/-- Safety theorem (67th language): Affirmative Japanese `"mada"` (*まだ* = "still") NEVER
    negates a red flag. -/
theorem japanese_mada_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ japaneseNegators) :
    japaneseNegatorInClause (xs ++ ["mada"]) = none := by
  have h1 : checkJapaneseNegatorAt (xs ++ ["mada"]) 1 = none := by
    unfold checkJapaneseNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["mada"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["mada"])[(xs ++ ["mada"]).length - 1] = "mada" := by
      simp [List.getElem_append_right]
    have hnv : "mada" ∉ japaneseNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkJapaneseNegatorAt (xs ++ ["mada"]) d = none := by
    intro d hd
    unfold checkJapaneseNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["mada"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["mada"])[(xs ++ ["mada"]).length - d] =
                  xs[(xs ++ ["mada"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["mada"]).length - d] ∉ japaneseNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [japaneseNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem japanese_negation_examples :
    japaneseNegatorInClause ["kodomo", "mada"] = none ∧
    japaneseNegatorInClause ["kodomo", "nai"] = some "nai" := by
  decide

end ToxRules.Japan
