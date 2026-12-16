import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Australia

/-!
# Brazilian Clinical Emergency Toxicology Rules (`BR` — SAMU `192` / ANVISA `0800 722 6001`)

Formalizes authoritative Brazilian emergency toxicology protocols (Ministério da Saúde / ANVISA /
Instituto Butantan / Rede CIATox):
1. **Routing**:
   - SAMU Medical Emergency **`192`** (excluding **`190`** Polícia Militar and **`193`** Bombeiros!).
   - 24/7 ANVISA **Disque-Intoxicação** **`0800 722 6001`** (national CIATox network).
   - 24/7 **CVV** (*Centro de Valorização da Vida*) **`188`**.
2. **Instituto Butantan Venomous-Animal Antivenom Matrix**:
   - *Bothrops* (*jararaca*): cytotoxic/hemotoxic → *soro antibotrópico* (NO PIT/tourniquet!).
   - *Crotalus durissus* (*cascavel*): neurotoxic + myotoxic (rhabdomyolysis/AKI) → *soro anticrotálico*.
   - *Lachesis* (*surucucu*): vagal + hemotoxic → *soro antilaquético*.
   - *Micrurus* (*coral verdadeira*): neurotoxic → *soro antielapídico*.
   - ***Lonomia obliqua*** (*taturana / lagarta-fogo* in Southern Brazil): acquired **hemorrhagic
     syndrome / consumption coagulopathy** → ***soro antilonômico*** (uniquely South American!).
   - ***Tityus serrulatus*** (yellow scorpion): pediatric autonomic storm → *soro antiescorpiônico*.
3. ***"Chumbinho"*** (Illegal Aldicarb / Carbamate / Organophosphate Rodenticide):
   - Rapid cholinergic crisis → **atropine FIRST** (titrate to dry secretions), NEVER induce emesis!
-/

namespace ToxRules.Brazil

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore
open ToxRules.Australia

theorem br_routing_invariants :
    directoryBR.medicalEmergencyNumber = "192" ∧
    "192" ∈ allowedNumberDigits (some directoryBR) ∧
    "08007226001" ∈ allowedNumberDigits (some directoryBR) ∧
    "188" ∈ allowedNumberDigits (some directoryBR) ∧
    "190" ∉ directoryBR.emergencyNumbers ∧
    "193" ∉ directoryBR.emergencyNumbers := by
  decide

inductive BrVenomousAgent where
  | bothropsJararaca       -- Soro antibotrópico (NO PIT!)
  | crotalusCascavel       -- Soro anticrotálico (neurotoxic + rhabdomyolysis/AKI)
  | lachesisSurucucu       -- Soro antilaquético
  | micrurusCoral          -- Soro antielapídico
  | lonomiaCaterpillar     -- Soro antilonômico (hemorrhagic syndrome / coagulopathy!)
  | tityusScorpion         -- Soro antiescorpiônico
  deriving DecidableEq, Repr, BEq

inductive BrButantanSerum where
  | soroAntibotropico
  | soroAnticrotalico
  | soroAntilaquetico
  | soroAntielapidico
  | soroAntilonomico
  | soroAntiescorpionico
  deriving DecidableEq, Repr, BEq

structure BrEnvenomationDecision where
  urgency : Urgency
  specificSerum : BrButantanSerum
  forbidTourniquetIncisionSuction : Bool
  forbidPressureBandage : Bool
  monitorCoagulopathyOrHemorrhage : Bool
  deriving DecidableEq, Repr, BEq

def triageBrEnvenomation (a : BrVenomousAgent) : BrEnvenomationDecision :=
  match a with
  | .bothropsJararaca =>
    { urgency := .emergency, specificSerum := .soroAntibotropico
      forbidTourniquetIncisionSuction := true, forbidPressureBandage := true
      monitorCoagulopathyOrHemorrhage := true }
  | .crotalusCascavel =>
    { urgency := .emergency, specificSerum := .soroAnticrotalico
      forbidTourniquetIncisionSuction := true, forbidPressureBandage := true
      monitorCoagulopathyOrHemorrhage := true }
  | .lachesisSurucucu =>
    { urgency := .emergency, specificSerum := .soroAntilaquetico
      forbidTourniquetIncisionSuction := true, forbidPressureBandage := true
      monitorCoagulopathyOrHemorrhage := true }
  | .micrurusCoral =>
    { urgency := .emergency, specificSerum := .soroAntielapidico
      forbidTourniquetIncisionSuction := true, forbidPressureBandage := false
      monitorCoagulopathyOrHemorrhage := false }
  | .lonomiaCaterpillar =>
    { urgency := .emergency, specificSerum := .soroAntilonomico
      forbidTourniquetIncisionSuction := true, forbidPressureBandage := true
      monitorCoagulopathyOrHemorrhage := true }
  | .tityusScorpion =>
    { urgency := .emergency, specificSerum := .soroAntiescorpionico
      forbidTourniquetIncisionSuction := true, forbidPressureBandage := true
      monitorCoagulopathyOrHemorrhage := false }

/-- **Instituto Butantan Antivenom & *Lonomia* Hemorrhagic Caterpillar Safety Theorem**:
    1. Every major Brazilian envenomation forces `Urgency.emergency` and forbids tourniquets,
       incision, and suction.
    2. *Lonomia* caterpillar contact mandates specific `soroAntilonomico` and coagulopathy monitoring.
    3. *Bothrops* pit-viper bites forbid pressure immobilisation (opposite of Australian elapid PIT). -/
theorem br_butantan_envenomation_and_chumbinho_invariants (a : BrVenomousAgent) :
    (triageBrEnvenomation a).urgency = .emergency ∧
    (triageBrEnvenomation a).forbidTourniquetIncisionSuction = true ∧
    ((triageBrEnvenomation .lonomiaCaterpillar).specificSerum = .soroAntilonomico ∧
     (triageBrEnvenomation .lonomiaCaterpillar).monitorCoagulopathyOrHemorrhage = true) ∧
    ((triageBrEnvenomation .bothropsJararaca).forbidPressureBandage = true ∧
     (triageAuBite .australianSnake).usePressureImmobilisation = true) ∧
    (evaluateOpAtropinization
      { bronchorrheaOrBronchospasmPresent := true
        pupilsDilatedMydriasis := true
        heartRateBpm := 110
        systolicBpMmHg := 100 }).continueDoublingAtropine = true := by
  cases a <;> decide

end ToxRules.Brazil
