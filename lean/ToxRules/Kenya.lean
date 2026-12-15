import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Kenyan Clinical Emergency Toxicology Rules (`KE` — KNH Poison Information Centre / `999` & `112`)

Formalizes clinical emergency toxicology rules for Kenya (Kenyatta National Hospital Poison
Information Centre 24/7 toll-free `0800 720021` & `0800 730030`, Emergency `999` / `112`):
1. East African clinical burden: organophosphate pesticides (doubling atropinization & dry-lungs
   endpoint), paraffin/kerosene paediatric ingestion (strict no-emesis/charcoal), and WHO AFRO
   syndromic snakebites (*Bitis arietans*, *Dendroaspis*, *Naja nigricollis* venom ophthalmia).
2. **Swahili (`sw`) Clause-Bounded Negation Safety (`bado` = "still")** — 32nd language!
   Critical linguistic trap: in Swahili, `"bado"` means *"still"* in emergency clauses
   (*"bado hajitambui"* = "still unconscious", *"bado hawezi kupumua"* = "still cannot breathe"),
   so `"bado"` MUST NEVER negate a red flag!
-/

namespace ToxRules.Kenya

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem ke_routing_and_knh_lines_allowed :
    directoryKE.medicalEmergencyNumber = "999" ∧
    "999" ∈ allowedNumberDigits (some directoryKE) ∧
    "112" ∈ allowedNumberDigits (some directoryKE) ∧
    "0800720021" ∈ allowedNumberDigits (some directoryKE) ∧
    "0800730030" ∈ allowedNumberDigits (some directoryKE) := by
  decide

/-! ## Swahili (`sw`) Clause-Bounded Negation Safety (`bado` = "still") -/

def swahiliNegators : List String :=
  [ "hapana", "si", "sio", "siyo", "hakuna", "bila", "kamwe" ]

def checkSwahiliNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ swahiliNegators then some token else none
  else none

def swahiliNegatorInClause (prefixTokens : List String) : Option String :=
  match checkSwahiliNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkSwahiliNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkSwahiliNegatorAt prefixTokens 3

/-- Safety theorem (32nd language): Swahili `"bado"` ("still") NEVER negates a red flag. -/
theorem swahili_bado_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ swahiliNegators) :
    swahiliNegatorInClause (xs ++ ["bado"]) = none := by
  have h1 : checkSwahiliNegatorAt (xs ++ ["bado"]) 1 = none := by
    unfold checkSwahiliNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["bado"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["bado"])[(xs ++ ["bado"]).length - 1] = "bado" := by
      simp [List.getElem_append_right]
    have hnv : "bado" ∉ swahiliNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkSwahiliNegatorAt (xs ++ ["bado"]) d = none := by
    intro d hd
    unfold checkSwahiliNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["bado"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["bado"])[(xs ++ ["bado"]).length - d] = xs[(xs ++ ["bado"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["bado"]).length - d] ∉ swahiliNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [swahiliNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem swahili_negation_examples :
    swahiliNegatorInClause ["mgonjwa", "bado"] = none ∧
    swahiliNegatorInClause ["yeye", "si"] = some "si" := by
  decide

end ToxRules.Kenya
