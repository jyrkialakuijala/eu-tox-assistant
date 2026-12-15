import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.AfricaMiddleEastCore
import ToxRules.Egypt

/-!
# Jordanian Clinical Emergency Toxicology Rules (`JO` — JNDPIC `109` / Emergency `911`)

Formalizes clinical emergency toxicology rules for Jordan (JNDPIC Jordan University Hospital
`109` / `+962 6 535 3444`, National Emergency `911`), inheriting WHO/MENATOX organophosphate,
aluminium phosphide, *Leiurus* scorpion, and *Daboia*/*Echis* viper invariants plus Arabic
`"lissa"` / `"mazal"` negation safety.
-/

namespace ToxRules.Jordan

open ToxRules.Routing
open ToxRules.AfricaMiddleEastCore

theorem jo_routing_and_clinical_invariants :
    directoryJO.medicalEmergencyNumber = "911" ∧
    "911" ∈ allowedNumberDigits (some directoryJO) ∧
    "109" ∈ allowedNumberDigits (some directoryJO) ∧
    "96265353444" ∈ allowedNumberDigits (some directoryJO) ∧
    triageAluminiumPhosphide.allowWaterOrAqueousLavage = false := by
  decide

end ToxRules.Jordan
