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

/-!
# ToxRules — Formal Verification of European Clinical Emergency Toxicology Rules

Root library module for the Lean 4 formalization of `european-toxicology-assistant`:

- `ToxRules.Basic`: Exact rational arithmetic `Q`, closed intervals with worst-case
  propagation soundness, the clinical `Urgency` lattice, and 10 formalized European
  jurisdictions (DACH+LI, FI, SE, NO, DK, UK, FR) plus EU/EEA extension points.
- `ToxRules.Routing`: Medical emergency numbers (15 FR, 112 DE/FI/SE/DK, 113 NO,
  144 AT/CH/LI, 999 UK), exact 16-state German partition, France's 9 CAPTV/ORFILA
  lines & `3114`, the 4 Nordic centres, the UK's `NHS 111` fallback service,
  verified-only callable lines, and provenance-isolated telephone allowlists.
- `ToxRules.Triage`: Deterministic triage invariants, clause-bounded negation, and
  the language-model safety floor (`assistant_never_lowers_urgency`).
- `ToxRules.BodyMass`: APLS formulas and all 17 German RKI KiGGS centile rows.
- `ToxRules.DoseAssessment`: Worst-case interval dose banding, unknown-age referral
  dominance, Rumack–Matthew nomogram, osmolal/anion gaps, and the 12-organ PSS.
- `ToxRules.Finland`, `ToxRules.Sweden`, `ToxRules.Norway`, `ToxRules.Denmark`,
  `ToxRules.UK`, `ToxRules.France`: Country-specific clinical emergency toxicology
  rules and cross-European comparison theorems.
-/
