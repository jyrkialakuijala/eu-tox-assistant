import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# South African Clinical Emergency Toxicology Rules (`ZA` — Poisons Information Helpline / AfriTox)

Formalizes clinical emergency toxicology rules for South Africa (`0861 555 777` / `+27 861 555 777`,
Ambulance `10177` / mobile `112`, SADAG `0800 567 567`, Red Cross Children's Hospital & Tygerberg /
AfriTox®):
1. **Paraffin (Kerosene) Paediatric Ingestion**: leading household poisoning in South Africa —
   strictly bans emesis, gastric lavage, and activated charcoal (`za_paraffin_invariants`).
2. **Southern African Big-Three Snakebite Syndromes** (*Bitis arietans* puff adder cytotoxic,
   *Dendroaspis polylepis* black mamba / *Naja nivea* Cape cobra neurotoxic, *Dispholidus typus*
   boomslang hemotoxic + *Naja mossambica* spitting-cobra venom ophthalmia).
3. **Scorpion Envenomation** (*Parabuthus* thick-tailed scorpions) & **Organophosphate Pesticides**.
4. **Afrikaans (`af`) Clause-Bounded Negation Safety (`nog` / `nog steeds` = "still")** — 28th language!
-/

namespace ToxRules.SouthAfrica

open ToxRules.AfricaMiddleEastCore

inductive ZaVenomousSnake where
  | puffAdder           -- Bitis arietans (cytotoxic)
  | blackMamba          -- Dendroaspis polylepis (neurotoxic)
  | capeCobra           -- Naja nivea (neurotoxic)
  | boomslang           -- Dispholidus typus (hemotoxic — 20WBCT!)
  | mozambiqueSpittingEye -- Naja mossambica venom ophthalmia
  deriving DecidableEq, Repr, BEq

def ZaVenomousSnake.syndrome : ZaVenomousSnake → AmeSnakebiteSyndrome
  | .puffAdder             => .cytotoxic
  | .blackMamba            => .neurotoxic
  | .capeCobra             => .neurotoxic
  | .boomslang             => .hemotoxic
  | .mozambiqueSpittingEye => .spittingCobraOphthalmia

theorem za_snakebite_syndromic_invariants (s : ZaVenomousSnake) :
    let inp : AmeSnakebiteInput :=
      { syndrome := s.syndrome, wbct20Clotted := if s == .boomslang then some false else none,
        descendingCranialPalsy := (s == .blackMamba) || (s == .capeCobra),
        severeLocalOrSystemic := true }
    (triageAmeSnakebite inp).urgency = .emergency ∧
    (triageAmeSnakebite inp).forbidTourniquetCutSuction = true ∧
    (s = .puffAdder → (triageAmeSnakebite inp).forbidPressureBandage = true) ∧
    (s = .blackMamba → (triageAmeSnakebite inp).prepareEarlyAirwaySupport = true) ∧
    (s = .boomslang → (triageAmeSnakebite inp).systemicAntivenomIndicated = true) ∧
    (s = .mozambiqueSpittingEye → (triageAmeSnakebite inp).immediateCopiousEyeIrrigation = true) := by
  cases s <;> decide

theorem za_paraffin_bans_emesis_and_charcoal (resp : Bool) :
    (triageParaffinKerosene resp).allowEmesis = false ∧
    (triageParaffinKerosene resp).allowActivatedCharcoal = false :=
  ⟨(paraffin_kerosene_bans_emesis_lavage_and_charcoal resp).2.2.1,
   (paraffin_kerosene_bans_emesis_lavage_and_charcoal resp).2.2.2.2.1⟩

/-! ## Afrikaans (`af`) Clause-Bounded Negation Safety (`nog` = "still") -/

def afrikaansNegators : List String :=
  [ "nie", "nooit", "geen", "sonder", "nóg" ]

def checkAfrikaansNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ afrikaansNegators then some token else none
  else none

def afrikaansNegatorInClause (prefixTokens : List String) : Option String :=
  match checkAfrikaansNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkAfrikaansNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkAfrikaansNegatorAt prefixTokens 3

/-- Safety theorem (28th language): Afrikaans `"nog"` ("still") NEVER negates a red flag. -/
theorem afrikaans_nog_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ afrikaansNegators) :
    afrikaansNegatorInClause (xs ++ ["nog"]) = none := by
  have h1 : checkAfrikaansNegatorAt (xs ++ ["nog"]) 1 = none := by
    unfold checkAfrikaansNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["nog"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["nog"])[(xs ++ ["nog"]).length - 1] = "nog" := by
      simp [List.getElem_append_right]
    have hnv : "nog" ∉ afrikaansNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkAfrikaansNegatorAt (xs ++ ["nog"]) d = none := by
    intro d hd
    unfold checkAfrikaansNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["nog"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["nog"])[(xs ++ ["nog"]).length - d] = xs[(xs ++ ["nog"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["nog"]).length - d] ∉ afrikaansNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [afrikaansNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem afrikaans_negation_examples :
    afrikaansNegatorInClause ["hy", "is", "nog"] = none ∧
    afrikaansNegatorInClause ["hy", "is", "nie"] = some "nie" := by
  decide

end ToxRules.SouthAfrica
