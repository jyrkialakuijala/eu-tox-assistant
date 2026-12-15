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

/-!
# ToxRules — Formal Verification of European Clinical Emergency Toxicology Rules

Root library module for the Lean 4 formalization of `european-toxicology-assistant`:

- `ToxRules.Basic`: Exact rational arithmetic `Q`, closed intervals with worst-case
  propagation soundness, the clinical `Urgency` lattice, and 14 formalized European
  jurisdictions (DACH+LI, FI, SE, NO, DK, UK, FR, IT, ES, PT, PL) plus EU/EEA
  extension points.
- `ToxRules.Routing`: Medical emergency numbers (15 FR, 112 DE/FI/SE/DK/IT/ES/PT/PL,
  113 NO, 144 AT/CH/LI, 999 UK), exact 16-state German partition, France's 9
  CAPTV/ORFILA lines & `3114`, Italy's 10 ISS Centri Antiveleni (5 confirmed 24 h
  + 5 unknown hours), Spain's SIT `91 562 04 20` (doctors-only `91 411 26 76`
  excluded), Portugal's CIAV `800 250 250` (superseded `808 250 143` excluded),
  Poland's 9 centres (4 verified callable + 5 unverified filtered, `alsoShowEmergencyNumber
  = true`), the 4 Nordic centres, the UK's `NHS 111` fallback service, verified-only
  callable lines, and provenance-isolated telephone allowlists.
- `ToxRules.Triage`: Deterministic triage invariants, clause-bounded negation, and
  the language-model safety floor (`assistant_never_lowers_urgency`).
- `ToxRules.BodyMass`: APLS formulas and all 17 German RKI KiGGS centile rows.
- `ToxRules.DoseAssessment`: Worst-case interval dose banding, unknown-age referral
  dominance, Rumack–Matthew nomogram, osmolal/anion gaps, and the 12-organ PSS.
- `ToxRules.Finland`, `ToxRules.Sweden`, `ToxRules.Norway`, `ToxRules.Denmark`,
  `ToxRules.UK`, `ToxRules.France`, `ToxRules.Italy`, `ToxRules.Spain`,
  `ToxRules.Portugal`, `ToxRules.Poland`: Country-specific clinical emergency
  toxicology rules and cross-European comparison theorems.
-/
