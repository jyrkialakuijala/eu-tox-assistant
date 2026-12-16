import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Indian Clinical Emergency Toxicology Rules (`IN` — `108` / `112` / AIIMS NPIC `1800-116-117`)

Formalizes authoritative Indian clinical emergency toxicology protocols (AIIMS NPIC `aiims.edu`,
WHO SEARO / Ministry of Health & Family Welfare):
1. **Routing**: Ambulance `108` / ERSS `112` + 24/7 toll-free AIIMS NPIC `1800-116-117`.
2. **Indian "Big Four" Snakebite Protocol** (*Daboia russelii*, *Echis carinatus*, *Naja naja*,
   *Bungarus caeruleus*): 20WBCT coagulopathy → polyvalent ASV, neurotoxic airway prep, strict
   ban on tourniquets/incisions/suction & viper pressure bandages.
3. **Aluminium Phosphide (*Celphos*) Strict NO-WATER Rule** & **Yellow Oleander (*Thevetia
   peruviana*) Cardiac Glycoside** bradycardia / AV-block / hyperkalaemia emergency protocol.
4. **Hindi (`hi`) `"abhi"` (*अभी*) & Tamil (`ta`) `"innum"` (*இன்னும்*) Clause-Bounded
   Negation Safety** — 70th & 71st languages!
-/

namespace ToxRules.India

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem in_routing_and_celphos_invariants :
    directoryIN.medicalEmergencyNumber = "108" ∧
    "108" ∈ allowedNumberDigits (some directoryIN) ∧
    "112" ∈ allowedNumberDigits (some directoryIN) ∧
    "1800116117" ∈ allowedNumberDigits (some directoryIN) ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false ∧
    (triageAmeSnakebite
      { syndrome := .hemotoxic
        wbct20Clotted := some false
        descendingCranialPalsy := false
        severeLocalOrSystemic := false }).systemicAntivenomIndicated = true := by
  decide

/-- Yellow Oleander (*Thevetia peruviana*) cardiac glycoside emergency protocol:
    severe bradycardia, AV block, and hyperkalaemia → mandatory emergency, continuous ECG,
    potassium/atropine/Fab/pacing readiness, no lay emesis. -/
structure YellowOleanderGuidance where
  urgency : Urgency
  continuousEcgAndPotassiumMonitoring : Bool
  atropineOrDigoxinFabReadiness : Bool
  allowLayEmesis : Bool
  deriving DecidableEq, Repr, BEq

def triageYellowOleander : YellowOleanderGuidance :=
  { urgency := .emergency
    continuousEcgAndPotassiumMonitoring := true
    atropineOrDigoxinFabReadiness := true
    allowLayEmesis := false }

theorem in_yellow_oleander_invariants :
    triageYellowOleander.urgency = .emergency ∧
    triageYellowOleander.continuousEcgAndPotassiumMonitoring = true ∧
    triageYellowOleander.atropineOrDigoxinFabReadiness = true ∧
    triageYellowOleander.allowLayEmesis = false := by
  decide

/-! ## Hindi (`hi`) `"abhi"` (*अभी*) & Tamil (`ta`) `"innum"` (*இன்னும்*) Negation Safety -/

def hindiNegators : List String :=
  [ "nahi", "nahin", "na", "mat", "bina", "kabhi-nahi" ]

def checkHindiNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ hindiNegators then some token else none
  else none

def hindiNegatorInClause (prefixTokens : List String) : Option String :=
  match checkHindiNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkHindiNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkHindiNegatorAt prefixTokens 3

/-- Safety theorem (70th language): Affirmative Hindi `"abhi"` (*अभी* = "still") NEVER negates. -/
theorem hindi_abhi_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ hindiNegators) :
    hindiNegatorInClause (xs ++ ["abhi"]) = none := by
  have h1 : checkHindiNegatorAt (xs ++ ["abhi"]) 1 = none := by
    unfold checkHindiNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["abhi"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["abhi"])[(xs ++ ["abhi"]).length - 1] = "abhi" := by
      simp [List.getElem_append_right]
    have hnv : "abhi" ∉ hindiNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkHindiNegatorAt (xs ++ ["abhi"]) d = none := by
    intro d hd
    unfold checkHindiNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["abhi"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["abhi"])[(xs ++ ["abhi"]).length - d] =
                  xs[(xs ++ ["abhi"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["abhi"]).length - d] ∉ hindiNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [hindiNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

def tamilNegators : List String :=
  [ "illai", "alla", "vendam", "indri", "villai" ]

def checkTamilNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ tamilNegators then some token else none
  else none

def tamilNegatorInClause (prefixTokens : List String) : Option String :=
  match checkTamilNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkTamilNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkTamilNegatorAt prefixTokens 3

/-- Safety theorem (71st language): Affirmative Tamil `"innum"` (*இன்னும்* = "still") NEVER negates. -/
theorem tamil_innum_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ tamilNegators) :
    tamilNegatorInClause (xs ++ ["innum"]) = none := by
  have h1 : checkTamilNegatorAt (xs ++ ["innum"]) 1 = none := by
    unfold checkTamilNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["innum"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["innum"])[(xs ++ ["innum"]).length - 1] = "innum" := by
      simp [List.getElem_append_right]
    have hnv : "innum" ∉ tamilNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkTamilNegatorAt (xs ++ ["innum"]) d = none := by
    intro d hd
    unfold checkTamilNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["innum"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["innum"])[(xs ++ ["innum"]).length - d] =
                  xs[(xs ++ ["innum"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["innum"]).length - d] ∉ tamilNegators :=
        hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [tamilNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem india_negation_examples :
    hindiNegatorInClause ["bachcha", "abhi"] = none ∧
    hindiNegatorInClause ["bachcha", "nahi"] = some "nahi" ∧
    tamilNegatorInClause ["kuzhandhai", "innum"] = none ∧
    tamilNegatorInClause ["kuzhandhai", "illai"] = some "illai" := by
  decide

end ToxRules.India
