import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage

/-!
# Greek Clinical Emergency Toxicology Rules (`GR` — Κέντρο Δηλητηριάσεων Athens)

Formalizes clinical emergency toxicology rules for Greece (`210 779 3777`, `112` / `166`,
Klimaka `1018`):
1. Viper bite (*δάγκωμα οχιάς*): immobilize limb below heart, remove jewelry, NO ice,
   incision, mouth suction, or tourniquet.
2. Button battery (*μπαταρία-κουμπί*): immediate hospital ED, NO emesis, NO food/water.
3. Wild mushrooms & paracetamol: never wait for symptoms, save raw/cooked remains, no lay emesis.
4. **Greek (`el`) Clause-Bounded Negation Safety (`akoma` = *ακόμα* "still")** — 22nd language.
-/

namespace ToxRules.Greece

structure GrViperFirstAid where
  urgency : Urgency
  immobilizeBelowHeartAndRemoveJewelry : Bool
  forbidIceIncisionSuctionTourniquet : Bool
  deriving DecidableEq, Repr, BEq

def triageGrViperBite (systemic : Bool) : GrViperFirstAid :=
  { urgency := if systemic then .emergency else .urgent
    immobilizeBelowHeartAndRemoveJewelry := true
    forbidIceIncisionSuctionTourniquet := true }

theorem gr_viper_invariants (s : Bool) :
    Urgency.urgent ≤ (triageGrViperBite s).urgency ∧
    (triageGrViperBite s).immobilizeBelowHeartAndRemoveJewelry = true ∧
    (triageGrViperBite s).forbidIceIncisionSuctionTourniquet = true := by
  cases s <;> decide

/-! ## Greek (`el`) Clause-Bounded Negation Safety (`akoma` = *ακόμα* "still") -/

def greekNegators : List String :=
  [ "den", "mi", "min", "pote", "kanenas", "kamia", "kanena", "choris", "oute" ]

def checkGreekNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let token := prefixTokens[prefixTokens.length - distance]'(by omega)
    if token ∈ greekNegators then some token else none
  else none

def greekNegatorInClause (prefixTokens : List String) : Option String :=
  match checkGreekNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkGreekNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkGreekNegatorAt prefixTokens 3

/-- Safety theorem (22nd European language): Greek `"akoma"` (*ακόμα* = "still") NEVER negates. -/
theorem greek_akoma_never_negates (xs : List String)
    (hNoNeg : ∀ t ∈ xs, t ∉ greekNegators) :
    greekNegatorInClause (xs ++ ["akoma"]) = none := by
  have h1 : checkGreekNegatorAt (xs ++ ["akoma"]) 1 = none := by
    unfold checkGreekNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["akoma"]).length := by simp
    rw [dite_eq_left hlen]
    have hget : (xs ++ ["akoma"])[(xs ++ ["akoma"]).length - 1] = "akoma" := by
      simp [List.getElem_append_right]
    have hnv : "akoma" ∉ greekNegators := by decide
    simp only [hget, hnv, ↓reduceIte]
  have hcheck : ∀ d, d ≥ 2 → checkGreekNegatorAt (xs ++ ["akoma"]) d = none := by
    intro d hd
    unfold checkGreekNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["akoma"]).length - d < xs.length := by simp at h ⊢; omega
      have hget : (xs ++ ["akoma"])[(xs ++ ["akoma"]).length - d] = xs[(xs ++ ["akoma"]).length - d] :=
        List.getElem_append_left hlt
      have hnv : xs[(xs ++ ["akoma"]).length - d] ∉ greekNegators := hNoNeg _ (List.getElem_mem hlt)
      simp only [hget, hnv, ↓reduceIte]
    · rfl
  simp [greekNegatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

theorem greek_negation_examples :
    greekNegatorInClause ["einai", "akoma"] = none ∧
    greekNegatorInClause ["den", "einai"] = some "den" := by
  decide

end ToxRules.Greece
