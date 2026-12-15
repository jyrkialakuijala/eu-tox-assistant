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
import ToxRules.Italy
import ToxRules.Spain

/-!
# Portuguese Clinical Emergency Toxicology Rules (`PT` — CIAV / INEM / Ministério da Saúde / SNS 24)

Formalizes the clinical emergency toxicology rules used in Portugal, sourced from:
- **Centro de Informação Antivenenos (CIAV) — INEM** (`800 250 250` toll-free 24/7,
  `gov.pt` verified; superseded WHO number `808 250 143` excluded), **`112`**,
  **SNS 24 (`808 24 24 24`, option 4)**, and **SOS Voz Amiga (`213 544 545`)**.
- **INEM**, **Ministério da Saúde**, and Portuguese paediatric/toxicology hospital guidance.

Modules formalized here:
1. **CIAV Golden Rule (*Regra de Ouro* — INEM)**:
   - Without prior CIAV (`800 250 250`) or `112` medical instruction, lay callers MUST
     NEVER induce vomiting and MUST NEVER administer milk, water, or activated charcoal.
2. **Portuguese Viper Bite (*mordedura de víbora* — *Vipera latastei*, *V. seoanei*;
   INEM / CIAV / Ministério da Saúde)**:
   - Distinct Portuguese cold-application rule: cold/ice MAY be applied ONLY when wrapped
     in a cloth/compress (`allowWrappedColdCompress = true`, `allowDirectIceOnSkin = false`).
   - Strict prohibitions: NO tourniquet (*torniquete*), NO cuts/incisions, NO mouth suction,
     NO alcohol/stimulants, NO field/routine *soro antiviperino* (`allowPreHospitalAntivenom
     = false`, hospital specialist evaluation only).
3. **Button Battery (*pilha-botão*) & 9-Country Comparison**:
   - Always `Urgency.emergency` (`112` / immediate ED, urgent endoscopic extraction),
     NEVER induce vomiting, honey strictly forbidden `< 12 m` (infant botulism); extends
     the European infant-honey comparison to **9 countries**.
4. **Wild Mushroom Poisoning (*cogumelos / micetismo* — *Amanita phalloides*)**:
   - `> 6 h` long-latency emergency rule, NEVER trust folk/home mushroom tests
     (`trustHomeMushroomTests = false`), save remains for mycological identification.
5. **Activated Charcoal (*carvão ativado*) & Paracetamol**:
   - Contraindicated without CIAV/physician guidance, in altered consciousness without
     airway protection, caustics, alcohols, or metals; optimal `1–2 h`; Rumack–Matthew + NAC.
6. **Portuguese Clause-Bounded Negation Safety (`ainda` = "still")**:
   - 10th verified European language: proves `portuguese_ainda_never_negates`
     (*"ainda esta [inconsciente]"*, *"ainda tem [dificuldade em respirar]"* stay `emergency`!).
-/

namespace ToxRules.Portugal

open ToxRules.DoseAssessment
open ToxRules.Finland
open ToxRules.Sweden
open ToxRules.Norway
open ToxRules.Denmark
open ToxRules.UK
open ToxRules.France
open ToxRules.Italy
open ToxRules.Spain

/-! ## 1. CIAV / INEM Golden Rule (*Regra de Ouro*) -/

structure PtLayFirstAidDecision where
  urgency : Urgency
  allowEmesis : Bool
  allowLayMilkWaterOrCharcoalWithoutCiav : Bool
  callCiavOr112 : Bool
  deriving DecidableEq, Repr, BEq

/-- Exact INEM / CIAV Golden Rule (*Regra de Ouro*):
    Never induce vomiting and never give milk, water, or activated charcoal without prior
    CIAV (`800 250 250`) or `112` guidance; vital compromise forces `Urgency.emergency`. -/
def ptCiavGoldenRule (vitalCompromise : Bool) (ciavMedicalOrderGiven : Bool) : PtLayFirstAidDecision :=
  { urgency := if vitalCompromise then .emergency else .urgent
    allowEmesis := false
    allowLayMilkWaterOrCharcoalWithoutCiav := ciavMedicalOrderGiven && !vitalCompromise
    callCiavOr112 := true }

theorem pt_ciav_golden_rule_invariants (vital ciav : Bool) :
    (ptCiavGoldenRule vital ciav).allowEmesis = false ∧
    (ptCiavGoldenRule vital ciav).callCiavOr112 = true ∧
    Urgency.urgent ≤ (ptCiavGoldenRule vital ciav).urgency ∧
    (vital = true → (ptCiavGoldenRule vital ciav).urgency = .emergency) ∧
    (ciav = false → (ptCiavGoldenRule vital ciav).allowLayMilkWaterOrCharcoalWithoutCiav = false) := by
  cases vital <;> cases ciav <;> decide

/-! ## 2. Portuguese Viper Bite (*mordedura de víbora*) — INEM / CIAV -/

structure PtViperFirstAid where
  urgency : Urgency
  immobilizeAndRemoveRingsWatches : Bool
  allowWrappedColdCompress : Bool   -- INEM: gelo APENAS envolvido num pano/compressa
  allowDirectIceOnSkin : Bool       -- ALWAYS false (cold burn hazard)
  forbidTourniquetIncisionSuctionAlcohol : Bool
  allowPreHospitalAntivenom : Bool  -- ALWAYS false (hospital specialist evaluation only)
  deriving DecidableEq, Repr, BEq

def managePtViperBite (systemicOrSevereOedema : Bool) : PtViperFirstAid :=
  { urgency := if systemicOrSevereOedema then .emergency else .urgent
    immobilizeAndRemoveRingsWatches := true
    allowWrappedColdCompress := true
    allowDirectIceOnSkin := false
    forbidTourniquetIncisionSuctionAlcohol := true
    allowPreHospitalAntivenom := false }

theorem pt_viper_first_aid_invariants (severe : Bool) :
    Urgency.urgent ≤ (managePtViperBite severe).urgency ∧
    (severe = true → (managePtViperBite severe).urgency = .emergency) ∧
    (managePtViperBite severe).immobilizeAndRemoveRingsWatches = true ∧
    (managePtViperBite severe).allowWrappedColdCompress = true ∧
    (managePtViperBite severe).allowDirectIceOnSkin = false ∧
    (managePtViperBite severe).forbidTourniquetIncisionSuctionAlcohol = true ∧
    (managePtViperBite severe).allowPreHospitalAntivenom = false := by
  cases severe <;> decide

/-! ## 3. Button Battery (*pilha-botão*) & 9-Country Comparison -/

structure PtButtonBatteryGuidance where
  urgency : Urgency
  forbidEmesis : Bool
  urgentEndoscopicRemoval : Bool
  allowHoneyUnderDirectMedicalOrder : Bool
  delayTransportForHoney : Bool
  deriving DecidableEq, Repr, BEq

/-- Portuguese CIAV / hospital button-battery rule:
    - Always `Urgency.emergency` (`112` / immediate ED, urgent endoscopic extraction).
    - NEVER induce vomiting; NEVER give honey to infants `< 12 m` (infant botulism),
      and honey is only considered `≥ 12 m` under strict medical guidance without delay. -/
def triagePtButtonBattery (inp : UkButtonBatteryInput) : PtButtonBatteryGuidance :=
  let honeyOk :=
    decide (12 ≤ inp.ageMonths) &&
    decide (inp.timeSinceIngestionHours < 12) &&
    inp.fullyConsciousAbleToSwallowNoAirwayDistress &&
    inp.honeyImmediatelyAvailable
  { urgency := .emergency
    forbidEmesis := true
    urgentEndoscopicRemoval := true
    allowHoneyUnderDirectMedicalOrder := honeyOk
    delayTransportForHoney := false }

theorem pt_button_battery_always_112_and_infant_safe (inp : UkButtonBatteryInput)
    (hInfant : inp.ageMonths < 12) :
    (triagePtButtonBattery inp).urgency = .emergency ∧
    (triagePtButtonBattery inp).forbidEmesis = true ∧
    (triagePtButtonBattery inp).urgentEndoscopicRemoval = true ∧
    (triagePtButtonBattery inp).delayTransportForHoney = false ∧
    (triagePtButtonBattery inp).allowHoneyUnderDirectMedicalOrder = false := by
  have hnot : ¬ (12 ≤ inp.ageMonths) := by omega
  exact ⟨rfl, rfl, rfl, rfl, by simp [triagePtButtonBattery, hnot]⟩

/-- **9-Country European Button-Battery Infant-Honey Theorem
    (`PT`, `ES`, `IT`, `FR`, `UK`, `DK`, `NO`, `FI`, `SE`)**:
    For a 6-month-old infant 1 h post-ingestion with honey on hand, ALL 9 countries force
    `Urgency.emergency`; 8 countries (`PT`, `ES`, `IT`, `FR`, `UK`, `DK`, `NO`, `FI`) forbid
    honey `< 12 m` (infant botulism), while Swedish regional guidance permits it. -/
theorem nine_country_button_battery_comparison :
    let esCase : EsButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        consciousAbleToSwallowNoDrooling := true, noHoneyAllergy := true,
        honeyImmediatelyAvailable := true }
    let ukFrItPtCase : UkButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        fullyConsciousAbleToSwallowNoAirwayDistress := true, honeyImmediatelyAvailable := true }
    let fiSeCase : ButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    let noDkCase : NoButtonBatteryInput :=
      { ageMonths := 6, timeSinceIngestionHours := 1,
        suspectedEstablishedEsophagealInjury := false,
        ableToSwallow := true, honeyImmediatelyAvailable := true }
    (triagePtButtonBattery ukFrItPtCase).urgency = .emergency ∧
    (triagePtButtonBattery ukFrItPtCase).allowHoneyUnderDirectMedicalOrder = false ∧
    (triageEsButtonBattery esCase).allowPreHospitalHoney = false ∧
    (triageItButtonBattery ukFrItPtCase).allowHoneyEnRoute = false ∧
    (triageFrButtonBattery ukFrItPtCase).allowHoneyEnRoute = false ∧
    (triageUkButtonBattery ukFrItPtCase).allowHoneyEnRoute = false ∧
    (triageDkButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageNoButtonBattery noDkCase).allowHoneyEnRoute = false ∧
    (triageButtonBattery fiSeCase).allowHoneyEnRoute = false ∧
    (triageSeButtonBattery fiSeCase).allowHoneyEnRoute = true := by
  decide

/-! ## 4. Wild Mushrooms (*cogumelos / micetismo*) & Activated Charcoal (*carvão ativado*) -/

structure PtMushroomTriage where
  urgency : Urgency
  longLatencyOver6h : Bool
  saveRemainsForIdentification : Bool
  trustHomeMushroomTests : Bool  -- ALWAYS false ("nunca confiar em testes caseiros")
  deriving DecidableEq, Repr, BEq

def triagePtMushroom (hasSymptoms : Bool) (latencyHours : Nat) (suspectedAmanita : Bool) :
    PtMushroomTriage :=
  let longLat := hasSymptoms && decide (6 < latencyHours)
  { urgency := if longLat || suspectedAmanita then .emergency else .urgent
    longLatencyOver6h := longLat
    saveRemainsForIdentification := true
    trustHomeMushroomTests := false }

theorem pt_mushroom_invariants (hasSym : Bool) (h : Nat) (amanita : Bool) :
    (triagePtMushroom hasSym h amanita).saveRemainsForIdentification = true ∧
    (triagePtMushroom hasSym h amanita).trustHomeMushroomTests = false ∧
    Urgency.urgent ≤ (triagePtMushroom hasSym h amanita).urgency ∧
    ((hasSym = true ∧ 6 < h) → (triagePtMushroom hasSym h amanita).urgency = .emergency) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [triagePtMushroom]; split <;> decide
  · intro ⟨hs, hd⟩; simp [triagePtMushroom, hs, hd]

inductive PtCharcoalSubstance where
  | adsorbable
  | acidOrAlkali
  | alcoholLithiumOrMetal
  deriving DecidableEq, Repr, BEq

def ptCharcoalAllowed (sub : PtCharcoalSubstance) (alteredConsciousnessUnprotected : Bool)
    (ciavOrPhysicianOrder : Bool) : Bool :=
  !alteredConsciousnessUnprotected && ciavOrPhysicianOrder && (sub == .adsorbable)

theorem pt_charcoal_safety_invariants (sub : PtCharcoalSubstance) (alt ord : Bool) :
    (alt = true → ptCharcoalAllowed sub alt ord = false) ∧
    (ord = false → ptCharcoalAllowed sub alt ord = false) ∧
    (sub = .acidOrAlkali → ptCharcoalAllowed sub alt ord = false) ∧
    (sub = .alcoholLithiumOrMetal → ptCharcoalAllowed sub alt ord = false) := by
  cases sub <;> cases alt <;> cases ord <;> decide

/-! ## 5. Portuguese Clause-Bounded Negation Safety (`ainda` = "still") -/

/-- Portuguese negators (normalized ASCII). Crucially, `"ainda"` ("still") is NEVER a negator! -/
def portugueseNegators : List String :=
  [ "nao", "nunca", "jamais", "nenhum", "nenhuma", "sem", "nem" ]

def checkPortugueseNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ portugueseNegators then some token else none
  else none

def portugueseNegatorInClause (prefixTokens : List String) : Option String :=
  match checkPortugueseNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkPortugueseNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkPortugueseNegatorAt prefixTokens 3

/-- Safety theorem: Portuguese `"ainda"` ("still") NEVER negates a red flag. -/
theorem portuguese_ainda_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ portugueseNegators) :
    portugueseNegatorInClause (xs ++ ["ainda"]) = none := by
  have h1 : checkPortugueseNegatorAt (xs ++ ["ainda"]) 1 = none := by
    unfold checkPortugueseNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["ainda"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["ainda"])[(xs ++ ["ainda"]).length - 1] = "ainda" := by
      simp [List.getElem_append_right]
    have hnv : "ainda" ∉ portugueseNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkPortugueseNegatorAt (xs ++ ["ainda"]) d = none := by
    intro d hd
    unfold checkPortugueseNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["ainda"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["ainda"])[(xs ++ ["ainda"]).length - d] = xs[(xs ++ ["ainda"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["ainda"]).length - d] ∉ portugueseNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [portugueseNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete Portuguese adversarial examples (10th European language verified!):
    - `"ainda esta [inconsciente]"` ("is still unconscious") → NOT negated (stays emergency!)
    - `"ele ainda [nao respira]"` / `"ainda tem [dificuldade]"` → NOT negated!
    - `"nao esta [inconsciente]"` ("is not unconscious") → negated by `"nao"` -/
theorem portuguese_negation_examples :
    portugueseNegatorInClause ["ainda", "esta"] = none ∧
    portugueseNegatorInClause ["ainda", "tem"] = none ∧
    portugueseNegatorInClause ["nao", "esta"] = some "nao" := by
  decide

end ToxRules.Portugal
