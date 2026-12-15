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
import ToxRules.Portugal
import ToxRules.Poland
import ToxRules.Ireland
import ToxRules.Belgium
import ToxRules.Netherlands
import ToxRules.Luxembourg
import ToxRules.Iceland
import ToxRules.Czechia
import ToxRules.Slovakia
import ToxRules.Hungary
import ToxRules.Estonia
import ToxRules.Latvia
import ToxRules.Lithuania
import ToxRules.Greece
import ToxRules.Cyprus
import ToxRules.Malta
import ToxRules.Croatia
import ToxRules.Slovenia
import ToxRules.Romania
import ToxRules.Bulgaria

/-!
# ToxRules — Formal Verification of European Clinical Emergency Toxicology Rules

Root library module for the Lean 4 formalization of `european-toxicology-assistant`,
covering **ALL 32 European countries** in `data/poison_centres.json` (all 27 EU
member states plus Switzerland, Liechtenstein, Norway, Iceland, and the United
Kingdom) and **27 European languages** of `"still" ≠ "not"` negation safety:

- `ToxRules.Basic`: Exact rational arithmetic `Q`, closed intervals with worst-case
  propagation soundness, the clinical `Urgency` lattice, and all 32 European
  jurisdictions.
- `ToxRules.Routing`: Complete verified routing records for all 32 countries
  (`all_32_european_countries_valid`, `all_32_european_countries_always_actionable`),
  covering every routing model (24/7 national, multi-centre partitions DE/FR/IT/PL,
  limited-hours IE 08:00–22:00 & MT 08:00–20:00, international-only LT, fallback
  services GB/NL, and professionals-only/unverified exclusions BG/CY/LV/SI/ES/PT/DE).
- `ToxRules.Triage`: Deterministic triage invariants, clause-bounded negation, and
  the language-model safety floor (`assistant_never_lowers_urgency`).
- `ToxRules.BodyMass`: APLS formulas and all 17 German RKI KiGGS centile rows.
- `ToxRules.DoseAssessment`: Worst-case interval dose banding, unknown-age referral
  dominance, Rumack–Matthew nomogram, osmolal/anion gaps, and the 12-organ PSS.
- Country modules (`Finland`, `Sweden`, `Norway`, `Denmark`, `Iceland`, `UK`,
  `Ireland`, `France`, `Italy`, `Spain`, `Portugal`, `Belgium`, `Netherlands`,
  `Luxembourg`, `Poland`, `Czechia`, `Slovakia`, `Hungary`, `Estonia`, `Latvia`,
  `Lithuania`, `Greece`, `Cyprus`, `Malta`, `Croatia`, `Slovenia`, `Romania`,
  `Bulgaria`): Country-specific clinical emergency toxicology rules, cross-European
  comparison theorems, and 27-language negation safety.
-/
