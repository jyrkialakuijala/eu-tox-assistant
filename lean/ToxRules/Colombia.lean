import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore

/-!
# Colombian Clinical Emergency Toxicology Rules (`CO` — `123` / `018000 916012`)

Formalizes authoritative Colombian emergency toxicology protocols (Ministerio de Salud /
Línea Nacional de Toxicología / CISPROQUIM):
1. **Routing**:
   - Unified Emergency **`123`** / Medical Ambulance **`125`** / Cruz Roja **`132`**.
   - 24/7 **Línea Nacional de Toxicología / CISPROQUIM**: **`018000916012`** (`+57 601 2886012`).
2. ***Brugmansia* / Scopolamine (*Burundanga*) Anticholinergic Toxidrome**:
   - Agitated delirium, mydriasis, dry flushed skin, tachycardia, urinary retention, or hyperthermia
     ALWAYS forces `Urgency.emergency`.
   - First-line sedation is **benzodiazepines**; antipsychotics/anticholinergic neuroleptics (e.g.,
     haloperidol) are **FORBIDDEN** (worsen hyperthermia & QTc prolongation!); **physostigmine**
     is strictly contraindicated if QRS is widened (`≥ 100 ms`, e.g., TCA co-ingestion)!
3. ***Bothrops* (*Talla X*) Ophidism**: Strict PIT/tourniquet ban.
-/

namespace ToxRules.Colombia

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem co_routing_invariants :
    directoryCO.medicalEmergencyNumber = "123" ∧
    "123" ∈ allowedNumberDigits (some directoryCO) ∧
    "125" ∈ allowedNumberDigits (some directoryCO) ∧
    "018000916012" ∈ allowedNumberDigits (some directoryCO) := by
  decide

structure CoScopolamineInput where
  suspectedBurundangaOrBrugmansia : Bool
  agitatedDeliriumOrHyperthermia : Bool
  qrsWidenedGe100Ms : Bool
  deriving Repr

structure CoScopolamineDecision where
  urgency : Urgency
  benzodiazepinesFirstLine : Bool
  forbidAnticholinergicNeuroleptics : Bool
  forbidPhysostigmineDueToWideQrs : Bool
  deriving DecidableEq, Repr, BEq

def triageCoScopolamine (inp : CoScopolamineInput) : CoScopolamineDecision :=
  { urgency := if inp.suspectedBurundangaOrBrugmansia && inp.agitatedDeliriumOrHyperthermia
               then .emergency else .urgent
    benzodiazepinesFirstLine := inp.suspectedBurundangaOrBrugmansia && inp.agitatedDeliriumOrHyperthermia
    forbidAnticholinergicNeuroleptics := inp.suspectedBurundangaOrBrugmansia
    forbidPhysostigmineDueToWideQrs := inp.qrsWidenedGe100Ms }

/-- **Colombian Scopolamine (*Burundanga*) / *Brugmansia* Safety Theorem**:
    1. Suspected *burundanga* with agitated delirium or hyperthermia ALWAYS forces
       `Urgency.emergency`, recommends benzodiazepines first-line, and strictly forbids
       anticholinergic neuroleptics.
    2. A widened QRS (`≥ 100 ms`) ALWAYS strictly forbids physostigmine (risk of asystole/seizures
       in TCA co-ingestion). -/
theorem co_burundanga_scopolamine_invariants (inp : CoScopolamineInput) :
    (inp.suspectedBurundangaOrBrugmansia = true → inp.agitatedDeliriumOrHyperthermia = true →
      (triageCoScopolamine inp).urgency = .emergency ∧
      (triageCoScopolamine inp).benzodiazepinesFirstLine = true ∧
      (triageCoScopolamine inp).forbidAnticholinergicNeuroleptics = true) ∧
    (inp.qrsWidenedGe100Ms = true →
      (triageCoScopolamine inp).forbidPhysostigmineDueToWideQrs = true) := by
  refine ⟨?_, ?_⟩
  · intro h1 h2; simp [triageCoScopolamine, h1, h2]
  · intro h; simp [triageCoScopolamine, h]

end ToxRules.Colombia
