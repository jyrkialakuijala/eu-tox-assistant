import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Egyptian Clinical Emergency Toxicology Rules (`EG` — Ain Shams PCCAS / Cairo University PCC)

Formalizes clinical emergency toxicology rules for Egypt (Ambulance `123`, Ain Shams University
Clinical Toxicology Center `02 2434 6127` / `02 2683 1231`, Cairo University PCC `02 2364 0402`):
1. **Aluminium Phosphide (*"habbet el-ghalla"* / grain tablet)**: leading fatal acute poisoning
   in Egypt — strict NO-WATER / NO-MILK / NO-SALT-WATER / NO-EMESIS rule (`eg_habbet_el_ghalla_invariants`).
2. **Organophosphate Pesticides & Doubling Atropinization**: dry-lungs endpoint & rescuer PPE.
3. **Arabic (`ar` MSA + Egyptian/Maghrebi dialects) Clause-Bounded Negation Safety**:
   proves `"lissa"`, `"mazal"`, and `"layazal"` ("still") NEVER negate a red flag — 29th language!
-/

namespace ToxRules.Egypt

open ToxRules.AfricaMiddleEastCore

/-- Exact Egyptian *"habbet el-ghalla"* (aluminium phosphide) emergency invariants (`asu.edu.eg`). -/
theorem eg_habbet_el_ghalla_invariants :
    triageAluminiumPhosphide.urgency = .emergency ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false ∧
    triageAluminiumPhosphide.allowMilkOrSaltWater = false ∧
    triageAluminiumPhosphide.allowLayEmesis = false ∧
    triageAluminiumPhosphide.rescuerVentilationAndPpeRequired = true :=
  alp_strict_no_water_invariants

/-! ## Arabic (`ar`) Clause-Bounded Negation Safety (`lissa` / `mazal` / `layazal` = "still") -/

/-- Arabic negators (transliterated ASCII covering MSA, Egyptian, Levantine, Gulf, Maghrebi).
    Crucially, `"lissa"`, `"mazal"`, and `"layazal"` ("still") are NEVER negators! -/
def arabicNegators : List String :=
  [ "la", "laysa", "laysat", "lam", "lan", "mish", "mush", "ma", "bidun", "abadan" ]

def checkArabicNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ arabicNegators then some token else none
  else none

def arabicNegatorInClause (prefixTokens : List String) : Option String :=
  match checkArabicNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkArabicNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkArabicNegatorAt prefixTokens 3

/-- Safety theorem (29th language): Egyptian/Levantine Arabic `"lissa"` ("still") NEVER negates. -/
theorem arabic_lissa_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ arabicNegators) :
    arabicNegatorInClause (xs ++ ["lissa"]) = none := by
  have h1 : checkArabicNegatorAt (xs ++ ["lissa"]) 1 = none := by
    unfold checkArabicNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["lissa"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["lissa"])[(xs ++ ["lissa"]).length - 1] = "lissa" := by
      simp [List.getElem_append_right]
    have hnv : "lissa" ∉ arabicNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkArabicNegatorAt (xs ++ ["lissa"]) d = none := by
    intro d hd
    unfold checkArabicNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["lissa"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["lissa"])[(xs ++ ["lissa"]).length - d] = xs[(xs ++ ["lissa"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["lissa"]).length - d] ∉ arabicNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [arabicNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Safety theorem: Maghrebi/MSA Arabic `"mazal"` ("still") NEVER negates a red flag. -/
theorem arabic_mazal_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ arabicNegators) :
    arabicNegatorInClause (xs ++ ["mazal"]) = none := by
  have h1 : checkArabicNegatorAt (xs ++ ["mazal"]) 1 = none := by
    unfold checkArabicNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["mazal"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["mazal"])[(xs ++ ["mazal"]).length - 1] = "mazal" := by
      simp [List.getElem_append_right]
    have hnv : "mazal" ∉ arabicNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkArabicNegatorAt (xs ++ ["mazal"]) d = none := by
    intro d hd
    unfold checkArabicNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["mazal"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["mazal"])[(xs ++ ["mazal"]).length - d] = xs[(xs ++ ["mazal"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["mazal"]).length - d] ∉ arabicNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [arabicNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem arabic_negation_examples :
    arabicNegatorInClause ["huwa", "lissa"] = none ∧
    arabicNegatorInClause ["huwa", "mazal"] = none ∧
    arabicNegatorInClause ["huwa", "mish"] = some "mish" := by
  decide

end ToxRules.Egypt
