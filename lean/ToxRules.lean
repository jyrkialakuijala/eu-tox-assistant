import ToxRules.Basic
import ToxRules.Routing
import ToxRules.Triage
import ToxRules.BodyMass
import ToxRules.DoseAssessment
import ToxRules.Finland
import ToxRules.Sweden
import ToxRules.Norway

/-!
# ToxRules — Formal Verification of European Clinical Emergency Toxicology Rules

Root library module for the Lean 4 formalization of `european-toxicology-assistant`:

- `ToxRules.Basic`: Exact rational arithmetic `Q`, closed intervals with worst-case
  propagation soundness, the clinical `Urgency` lattice, and European jurisdictions
  (DACH+LI, Finland, Sweden, and Norway as first-class clinical cores, plus UK and other EU/EEA).
- `ToxRules.Routing`: Medical emergency numbers (112 DE/FI/SE, 113 NO, 144 AT/CH/LI, 999 UK),
  exact partition of Germany's 16 Bundesländer across the 7 active poison centres
  (excluding closed Homburg), Finland's HUS Myrkytystietokeskus & MIELI lines,
  Sweden's Giftinformationscentralen (`112` / `010-456 67 00`) & Mind (`90101`),
  Norway's Giftinformasjonen (`22 59 13 00`) & Mental Helse (`116 123`) / Kirkens SOS
  (`22 40 00 40`), verified-only callable lines, and provenance-isolated telephone allowlists.
- `ToxRules.Triage`: Deterministic triage invariants (no "no action needed", red-flag
  emergency dominance, unknown-substance `urgent` fallback, clause-bounded negation
  protecting standalone German `"noch"` and cross-clause red flags) and the
  language-model safety floor (LLM can never lower urgency or leak unknown numbers
  or unfilled `{emergency}` placeholders).
- `ToxRules.BodyMass`: Exact rational formalization of the APLS formulas and all 17
  rows of the German RKI KiGGS weight-for-age centile table, proving positive lower
  bounds (`0 < low`) and full bracket/estimate containment for every child age `< 13 y`.
- `ToxRules.DoseAssessment`: Generic worst-case interval dose banding soundness,
  unknown-age worst-case referral dominance, Paracetamol / Iron / Aspirin rules
  (including DACH conservatism and German Aspirin pediatric warning gap),
  Rumack–Matthew nomogram window / UK 15 h extrapolation / line dominance,
  osmolal & anion gap / toxic alcohol thresholds, and the 12-organ-system
  Poisoning Severity Score (Persson et al. 1998).
- `ToxRules.Finland`: Finnish clinical emergency toxicology rules (HUS
  Myrkytystietokeskus / Duodecim / Lääkärilehti / Fimea / HUSLAB / Fimlab / NordLab):
  activated charcoal (`lääkehiili`) contraindications and dosing, lay emesis ban,
  Finnish paracetamol massive-overdose intensified NAC (`≥ 400 mg/kg` or `≥ 30 g` →
  `450 mg/kg / 25 h`) & SI molar nomogram (`µmol/L`), viper bite (`kyyn purema`)
  triage & *Kyypakkaus* invariance, button battery (`nappiparisto`) & infant-safe
  honey rule, lethal wild mushroom latency (*valkokärpässieni*, *suippumyrkkyseitikki*,
  *korvasieni*), toxic alcohol molar rules (`mmol/L`), ibuprofen/iron thresholds, and
  Finnish `"vielä"` ("still") negation safety.
- `ToxRules.Sweden`: Swedish clinical emergency toxicology rules
  (Giftinformationscentralen / Läkemedelsverket / 1177 / ePed / VGR / Region Kronoberg):
  activated charcoal (`medicinskt kol`) fixed pediatric (`10 g`, 1 m–10 y) & adult
  (`25–50 g`) dosing and contraindications, GIC paracetamol thresholds & SI molar
  nomogram (`1000 / 700 / 500 / 350 µmol/L`, `> 2000 µmol/L` massive alert,
  `depotpreparat` empirical NAC), viper bite (`huggormsbett`) hospital & cortisone
  invariance (including trunk/*bål* high-risk site), button battery (`knappcellsbatteri`)
  with machine-checked FI vs. SE infant-honey policy comparison, 5 lethal Swedish
  mushrooms (`giftsvampar`), GIC `1.25 × S-etanol` osmolal gap & toxic alcohol rules,
  iron / ibuprofen / Nordic salicylate (`> 125 mg/kg`) cross-European ordering, and
  Swedish `"fortfarande"` / `"ännu"` negation safety.
- `ToxRules.Norway`: Norwegian clinical emergency toxicology rules
  (Giftinformasjonen / Helsebiblioteket / Helsenorge / Legevakthåndboken / Felleskatalogen):
  liquid charcoal suspension (`kullmikstur`) dosing & cyanide/corrosive/petroleum exclusions,
  paracetamol (`75 mg/kg` risk / `150 mg/kg` standard / `> 12 g` / `> 500 mg/kg` massive,
  2-bag 20 h NAC), viper bite (`huggormbitt`) triage with Norway's explicit **ACE-inhibitor**
  risk group & cortisone invariance, button battery (`knappcellebatteri`) with explicit
  charcoal ban & 3-country Nordic infant-honey comparison (`NO`/`FI` vs. `SE`), 5 lethal
  Norwegian wild mushrooms (`giftsopper`), fomepizole auto-induction schedule (`15 / 10 / 15 mg/kg`,
  q4h in dialysis) & toxic alcohol dialysis/stop thresholds, iron deferoxamine at `> 50 mg/kg`
  (stricter than FI/SE/US `60 mg/kg`), ibuprofen / salicylate 4-region threshold comparison,
  and Norwegian `"fortsatt"` / `"fremdeles"` negation safety.
-/
