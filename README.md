# European toxicology assistant

First aid and triage for poisoning emergencies, for the general public in
Europe, with Germany, Austria and Switzerland as the first priority and German
as a first-class language next to English.

> **Status: research prototype. Not for public use.**
> The first aid texts are a draft that no clinical toxicologist has reviewed,
> the web interface is unfinished, and the language-model layer has never been
> run against a live model. The server refuses to start with draft content
> unless told otherwise. In an emergency call 112, or your poison centre.

## What it is

Three layers, built so that the most reliable one always has the last word on
urgency:

1. **Deterministic triage** (`web/triage.js`). Free text in German or English
   is matched against a bilingual first aid knowledge base. Any emergency sign
   forces "call the emergency number now". An unknown substance falls back to
   "call the poison centre now". The result is never "no action needed".
2. **Language model** (`server/assistant.js`). A Claude model reads free text,
   asks for the one missing fact that matters, and explains the knowledge
   base's advice. It may raise the urgency of the deterministic result and can
   never lower it. It may name only telephone numbers that come from the
   structured directory.
3. **Scientific core** (`science/`). Toxicokinetic models, dose assessment and
   toxidrome classification on cited constants. It is not shown to the public
   and not connected to the other two layers yet.

## Design rules

- **Escalate when unsure.** Matching errs towards the higher urgency. The only
  mechanism that lowers it is a negation in front of an emergency sign ("not
  unconscious"), limited to the same clause, and every match it suppresses is
  reported in the result's trace.
- **No doses for the public.** The public layers never state a toxic dose or
  call an exposure harmless; that judgement belongs to the poison centre.
- **A limit never withholds first aid.** When the model is unavailable, over
  budget or rate limited, the response still carries the deterministic result.
- **Every number has a source.** Telephone numbers and toxicological constants
  carry the page they were read on and a `verified` flag. What could not be
  confirmed is left empty or flagged, not guessed.
- **Nothing typed is stored.** Request content is neither logged nor kept;
  only counts of requests and tokens are.

## Layout

| Path | Content |
|---|---|
| `data/knowledge_base.json` | 26 first aid topics and a general fallback, 8 emergency signs and 4 exposure routes, in German and English, with matching keywords. Draft. |
| `data/poison_centres.json` | Public poison lines of the 27 EU members, Iceland, Liechtenstein, Norway, the United Kingdom and Switzerland, with its own `field_definitions`. |
| `data/toxicology_reference.json` | Constants in coherent SI units, each with its published form, citation and verification record. |
| `web/triage.js` | The triage engine: pure functions, shared by browser and server. |
| `web/poison_centres.js` | Reading and validating the directory. |
| `web/` (other files) | Page skeleton, styles and interface text. The application script, service worker and manifest are not written yet. |
| `server/app.js` | Request handling with injected data, model function and clock. |
| `server/assistant.js` | Prompt, model call and the checks on its answer. |
| `server/server.js` | Entry point: validates the data, serves files and `POST /api/chat`. |
| `science/` | `toxicokinetics.js`, `dose_assessment.js`, `toxidromes.js`, `units.js`. |
| `lean/` | Lean 4 formalization (`ToxRules`) of the safety invariants, European routing (14 countries), KiGGS body-mass table, dose bands, Rumack–Matthew nomogram and PSS, plus `verify_against_json.py`. |
| [`docs/lean4_toxicology_llm_presentation.html`](docs/lean4_toxicology_llm_presentation.html) | Self-contained 11-slide HTML presentation: *Why Lean 4 Is Not a Bad Idea Between Emergency Toxicology and LLMs*. |
| `tests/` | 195 tests, among them 110 German and English triage scenarios. |

## Run

Needs Node.js 22 or later.

```sh
# Install the one dependency (the Anthropic SDK).
npm install

# Run all tests. They make no model calls and need no credentials.
npm test

# Start the server for testing. Without ALLOW_DRAFT_CONTENT=1 it refuses to
# start, because the knowledge base is an unreviewed draft.
ALLOW_DRAFT_CONTENT=1 npm start

# In a second terminal: ask the chat endpoint. Without model credentials the
# answer is the deterministic triage alone, with assistant_available false.
curl -s -X POST localhost:8080/api/chat -H 'Content-Type: application/json' -d '{"messages":[{"role":"user","content":"Kind hat Rohrreiniger getrunken"}],"language":"de","country":"DE"}'
```

The model layer uses the credentials the Anthropic SDK finds: an `ant auth
login` profile, or `ANTHROPIC_API_KEY`.

### Server settings

| Variable | Default | Meaning |
|---|---|---|
| `PORT`, `HOST` | `8080`, `127.0.0.1` | Where to listen. Meant to sit behind a reverse proxy that terminates TLS. |
| `TRUSTED_PROXY_HOPS` | `0` | Number of your own proxies in front. The client address is then taken from that entry of `X-Forwarded-For`; with `0` the header is ignored. |
| `ASSISTANT_CALLS_PER_HOUR`, `ASSISTANT_CALLS_PER_DAY` | `600`, `5000` | Service-wide caps on model calls. Above them, answers are deterministic only. |
| `ALLOW_DRAFT_CONTENT` | unset | Set to `1` to serve a draft knowledge base, for testing only. |
| `MAX_DIRECTORY_AGE_DAYS` | `183` | Warn at startup when the telephone numbers are older. |

Both data files are read once at startup and served to browsers from that
same copy; a change to a data file takes effect at the next restart.

## The triage engine

Input is free text plus optional ticked emergency signs and routes. Output is
an urgency (`emergency`, `urgent` or `advice`), the matched topics, signs and
routes, and a trace of every keyword match.

- Text is lower-cased and German is transliterated (ä to ae, ß to ss), so
  "Spülmittel" and "Spuelmittel" match alike. Keywords of both languages are
  always active.
- A keyword matches at the start of a word. A leading `*` lets it match inside
  a compound ("Giftpilz"). A match inside a longer match of another entry is
  dropped: "dishwasher tablet" does not also count as "tablet".
- No text names an emergency number. `{emergency}` stands for the medical
  emergency number of the person's country (144 in Switzerland and Austria,
  112 when the country is unknown) and is filled in when a result is shown.
- A negation word suppresses an emergency sign only within its clause. German
  "noch" means "still" unless it follows "weder".

## The scientific core

All quantities are in coherent SI units (kg, s, m³, mol), so the equations
carry no conversion factors; `science/units.js` converts at the boundary.

- **Toxicokinetics:** one-compartment model with first-order absorption and
  elimination (Bateman function), the bolus bound, exponential nomogram lines,
  and the Widmark zero-order model of ethanol.
- **Dose assessment:** uncertain amounts and body masses are intervals and the
  reported band is that of the worst case. A child's unknown body mass is
  bounded by the 3rd and 97th weight-for-age centiles of the German KiGGS
  reference. Includes the Rumack–Matthew
  paracetamol nomogram (refuses outside 4 to 24 h, flags extrapolation),
  elemental iron, osmolal and anion gap, and the Poisoning Severity Score.
- **Toxidromes:** a naive Bayes classifier over six toxidromes and a
  background class, with expected information gain to choose the next finding
  to examine. Its likelihoods are expert-elicited priors, not measured
  frequencies, and every result says so.

41 of the 47 flagged entries in `data/toxicology_reference.json` were
confirmed against a fetched page, about half of them through a secondary
source or a derivation; each entry records which. Unconfirmed: the Widmark
factors, the density of blood, the paracetamol absorption half-life, the
infant body mass formula and the toxidrome table as a whole.

## The poison centre directory

57 of 67 lines carry a number read from a live page on 2026-12-14; the others
carry none. Germany's seven centres are mapped to the 16 federal states. Each line
has a kind (public poison line, fallback health service, professionals only),
the tier of its source and whether its hours were verified. Text on how an
entry was established sits in `provenance`, which may quote numbers that must
not be dialled and is never shown to users or to the model. Each verified line
carries the date it was checked and a `next_review` date (92 days later for
Germany, Austria and Switzerland, 183 days elsewhere); a test fails when one
has passed. Lines with limited hours carry them as clock times in a time zone,
and the model is told when such a line is closed.

## Known limits

- The first aid texts are unreviewed by a clinician. On 2026-12-15 a language
  model compared every entry with fetched pages of poison centres and public
  health bodies (128 source records, stored with each entry) and changed the
  texts where a source from Germany, Austria or Switzerland contradicted them.
  Each entry lists the statements that no fetched page confirmed. This does
  not replace the clinical review.
- Poison centres disagree among themselves on some points, for example how
  much to drink after swallowing a corrosive and whether to give a defoamer
  before calling. The texts take the cautious reading; a reviewer must settle
  these.
- Most thresholds rest on United States and United Kingdom guidance. Sources
  from Germany, Austria and Switzerland are recorded next to them
  (`regional_guidance`), and a test checks that the paracetamol and iron
  bands are not laxer than those. No Austrian nomogram line, no German
  poison centre threshold document and no graded aspirin thresholds were
  found.
- Crisis lines were read from live pages for 30 of the 32 countries (none
  confirmed for Bulgaria and Liechtenstein); four of them come from a
  directory, not the service's own site.
- Keyword matching does not understand sentences. It is biased towards
  escalation, so it will sometimes ask for an emergency call that a person
  would not.
- A tool that assigns urgency to a medical situation is likely medical-device
  software under the EU MDR and the Swiss MedDO. No intended-purpose statement
  or classification exists yet.

## Formal verification (`lean/`)

> **Slide deck:** [Why Lean 4 Is Not a Bad Idea Between Emergency Toxicology and LLMs](docs/lean4_toxicology_llm_presentation.html) (self-contained HTML presentation — open directly in a browser).

`lean/ToxRules/` contains a Lean 4 formalization (no `sorry`, no custom axioms)
of the clinical and routing invariants over exact rational arithmetic `Q`:

- **`ToxRules.Basic`**: exact rational arithmetic, closed-interval worst-case
  propagation soundness, the `Urgency` lattice, and DACH+LI, Finland (`FI`),
  Sweden (`SE`), Norway (`NO`), Denmark (`DK`), United Kingdom (`GB`), France
  (`FR`), Italy (`IT`), Spain (`ES`), Portugal (`PT`), Poland (`PL`), and
  European jurisdictions.
- **`ToxRules.Routing`**: medical emergency numbers (15 FR, 112 DE/FI/SE/DK/IT/ES/PT/PL,
  113 NO, 144 AT/CH/LI, 999 UK), exact partition of all 16 German federal
  states across the 7 active poison centres (Saarland routed to Mainz, closed
  Homburg excluded from the allowlist), Finland's HUS Myrkytystietokeskus,
  Sweden's Giftinformationscentralen, Norway's Giftinformasjonen, Denmark's
  Giftlinjen, the UK's fallback-service routing (`999` / `NHS 111`), France's
  9 CAPTV/ORFILA lines and `3114`, Italy's 10 ISS Centri Antiveleni (5
  confirmed 24 h + 5 unknown hours) and Telefono Amico Italia, Spain's national
  SIT `91 562 04 20` and `024` (doctors-only `91 411 26 76` excluded),
  Portugal's CIAV `800 250 250` (superseded `808 250 143` excluded), Poland's
  9 regional toxicology centres (4 verified callable + 5 unverified filtered
  out, `alsoShowEmergencyNumber = true`), and verified-only / provenance-isolated
  telephone allowlists.
- **`ToxRules.Triage`**: red-flag dominance, unknown-substance `urgent`
  fallback, clause-bounded negation (standalone German `"noch"` never suppresses
  a red flag; negation never crosses clause boundaries), and the language-model
  urgency floor and guardrail soundness.
- **`ToxRules.BodyMass`**: APLS formulas and all 17 rows of the German RKI KiGGS
  weight-for-age table, proving strictly positive weight bounds (`0 < low`) and
  full bracket/estimate containment for every child age under 13 years.
- **`ToxRules.DoseAssessment`**: worst-case interval dose banding soundness,
  unknown-age worst-case referral dominance, paracetamol / iron / aspirin
  thresholds (including DACH conservatism and the German aspirin 100 mg/kg
  pediatric warning), Rumack–Matthew nomogram window / UK 15 h extrapolation /
  line dominance, osmolal and anion gaps, and the 12-organ-system Poisoning
  Severity Score.
- **`ToxRules.Finland`**: Finnish clinical emergency toxicology rules (HUS
  Myrkytystietokeskus, Duodecim, Lääkärilehti, Fimea, HUSLAB, Fimlab, NordLab):
  activated charcoal (`lääkehiili`) contraindications and dosing, lay emesis
  ban, paracetamol massive-overdose intensified NAC (`≥ 400 mg/kg` or `≥ 30 g` →
  `450 mg/kg / 25 h`) and SI molar nomogram (`µmol/L`), viper bite
  (`kyyn purema`) triage and *Kyypakkaus* invariance, button battery
  (`nappiparisto`) and infant-safe honey rule, lethal wild mushroom latency
  (*valkokärpässieni*, *suippumyrkkyseitikki*, *korvasieni*), toxic alcohol
  molar rules (`mmol/L`), ibuprofen/iron thresholds, and Finnish `"vielä"`
  ("still") negation safety.
- **`ToxRules.Sweden`**: Swedish clinical emergency toxicology rules
  (Giftinformationscentralen, Läkemedelsverket, 1177, ePed, VGR, Region
  Kronoberg): activated charcoal (`medicinskt kol`) fixed pediatric (`10 g`,
  1 m–10 y) and adult (`25–50 g`) dosing and contraindications, GIC paracetamol
  thresholds and SI molar nomogram (`1000 / 700 / 500 / 350 µmol/L`,
  `> 2000 µmol/L` massive alert, `depotpreparat` empirical NAC), viper bite
  (`huggormsbett`) hospital and cortisone invariance (including trunk/*bål*
  high-risk site), button battery (`knappcellsbatteri`) with machine-checked FI
  vs. SE infant-honey policy comparison, 5 lethal Swedish wild mushrooms
  (`giftsvampar`), GIC `1.25 × S-etanol` osmolal gap and toxic alcohol rules,
  iron / ibuprofen / Nordic salicylate (`> 125 mg/kg`) cross-European ordering,
  and Swedish `"fortfarande"` / `"ännu"` negation safety.
- **`ToxRules.Norway`**: Norwegian clinical emergency toxicology rules
  (Giftinformasjonen / FHI, Helsebiblioteket, Helsenorge, Legevakthåndboken,
  Felleskatalogen): liquid charcoal suspension (`kullmikstur`) dosing and
  cyanide / corrosive / petroleum exclusions, paracetamol (`75 mg/kg` high-risk,
  `150 mg/kg` / `> 12 g` standard, `> 500 mg/kg` massive, 2-bag 20 h NAC), viper
  bite (`huggormbitt`) triage with Norway's explicit **ACE-inhibitor** risk group
  and cortisone invariance, button battery (`knappcellebatteri`) with explicit
  charcoal ban and 3-country Nordic infant-honey comparison (`NO`/`FI` vs. `SE`),
  5 lethal Norwegian wild mushrooms (`giftsopper`), fomepizole auto-induction
  schedule (`15 / 10 / 15 mg/kg`, q4h in dialysis) and toxic alcohol thresholds,
  iron deferoxamine at `> 50 mg/kg` (stricter than FI/SE/US `60 mg/kg`),
  ibuprofen / salicylate 4-region comparison, and Norwegian `"fortsatt"` /
  `"fremdeles"` negation safety.
- **`ToxRules.Denmark`**: Danish clinical emergency toxicology rules
  (Giftlinjen / Bispebjerg Hospital, Sundhed.dk, Lægehåndbogen, Region
  Nordjylland, Fødevarestyrelsen): 3-tier activated charcoal dosing (`12.5 g`
  `< 4 y`, `1 g/kg` `4–12 y`, `50 g` adults) and `200 g / 12 h` multi-dose cap,
  Denmark's strictly lowest standard paracetamol threshold (`> 125 mg/kg` /
  `> 6 g`) and 2-bag 20 h NAC with `110 kg` weight cap (`≤ 33 g`) and 20 h
  ALAT/paracetamol stop criteria, viper bite (`hugormebid`) triage and steroid
  invariance, complete 4-country Nordic button-battery infant-honey comparison,
  4 lethal Danish wild mushrooms (`giftsvampe`), toxic alcohols (`22–28 mmol/L`
  ethanol fallback), iron / ibuprofen / salicylate alignment, and Danish
  `"stadig"` / `"endnu"` negation safety.
- **`ToxRules.UK`**: United Kingdom clinical emergency toxicology rules (MHRA
  2012, RCEM, NPIS / TOXBASE, NHS, BNF): SNAP 12-hour 2-bag NAC (`100 + 200 =
  300 mg/kg`, `110 kg` weight cap `≤ 33 g`, 10-hour stop/extension criteria),
  MHRA `100 mg/L` single treatment line and `75 mg/kg` assessment threshold,
  activated charcoal safety and `50 g` cap, UK adder bite (`999`, `≥ 24 h` obs,
  paracetamol allowed / NSAIDs forbidden), button battery and 5-country
  European infant-honey comparison, TOXBASE salicylate / ibuprofen / iron
  thresholds and 6-region European summary, and English `"still"` negation
  safety.
- **`ToxRules.France`**: French clinical emergency toxicology rules (SFMU,
  SRLF, CAPTV, ANSES, HAS, santé.fr, Vidal, CHU Lille): Audebert / CAPTV
  viper envenomation grading (Grades 0, 1, 2A, 2B, 3) and Viperfav® antivenom
  equivalence (`grade ≥ 2 ↔ Viperfav®`) with *garrot*/*Aspivenin*/ice bans,
  the French "6-hour rule" (*règle des 6 heures* — digestive symptoms `≥ 6 h`
  post-mushroom meal hospitalize both patient and all asymptomatic co-diners),
  HAS/ANSES button battery (`15` SAMU, X-ray `< 2 h`, charcoal ban) and
  6-country European infant-honey comparison, activated charcoal 10:1 ratio,
  toxic alcohols (`1 mg/kg/h` continuous fomepizole during dialysis, SI molar
  conversions), and French `"encore"` / `"toujours"` negation safety.
- **`ToxRules.Italy`**: Italian clinical emergency toxicology rules (ISS,
  Ministero della Salute, CAV Milano Niguarda, CAV Pavia Maugeri, Ospedale
  Pediatrico Bambino Gesù, SIMEU): viper bite (*morso di vipera*, Grades 0–3,
  `8–12 h` Grade 0 observation stricter than France's `6 h`, strict ban on
  pre-hospital/IM *siero antivipera* and *laccio emostatico*/incision/suction/alcohol),
  button battery (*pila a bottone*, `112`, `10 mL × 6` honey rule `≥ 12 m`) and
  7-country European infant-honey comparison, wild mushroom long-latency (`> 6 h`)
  *sindrome falloidea* (thermostable α-amanitin) and *sindrome orellanica*
  (`36 h – 17 d`) rules, activated charcoal (*carbone attivo*) safety
  invariants, paracetamol (`150 mg/kg` / `10 g`) and 2-bag/3-bag `300 mg/kg`
  i.v. NAC equivalence, and Italian `"ancora"` negation safety.
- **`ToxRules.Spain`**: Spanish clinical emergency toxicology rules (SEUP,
  AEP, SEMES, FETOC, Red de Antídotos, SIT/INTCF): viper bite (*mordedura de
  víbora*, Grades 0–III, Viperfav® `4 mL` vial in `100 mL` saline over `1 h`,
  max `3` vials with `≥ 5 h` interval, `≥ 24 h` post-antivenom obs, no
  subcutaneous/local serum or tourniquets), button battery (*pila de botón*,
  `10 mL × 6` honey `≥ 12 m` + hospital `1 g × 3` sucralfate bridge) and
  8-country European infant-honey comparison, wild mushroom `> 6 h` latency
  rule (*síndrome faloidiano*/*orellánico*/*giromítrico*), activated charcoal
  with oral-NAC adsorption interaction (prioritizing i.v. NAC), Prescott 21 h
  3-phase i.v. NAC (`150 + 50 + 100 = 300 mg/kg`, `INR > 1.3` trigger), and
  Spanish `"todavía"` / `"aún"` negation safety.
- **`ToxRules.Portugal`**: Portuguese clinical emergency toxicology rules
  (CIAV / INEM, Ministério da Saúde, SNS 24): CIAV Golden Rule (*Regra de Ouro*
  — no lay emesis/milk/water/charcoal without CIAV order), viper bite
  (*mordedura de víbora* — wrapped cold compress allowed, direct ice forbidden,
  hospital-only *soro antiviperino*), button battery (*pilha-botão*) and
  9-country European infant-honey comparison, wild mushroom `> 6 h` rule
  (never trust home tests), activated charcoal safety, and Portuguese `"ainda"`
  negation safety.
- **`ToxRules.Poland`**: Polish clinical emergency toxicology rules (PTTK,
  Ośrodki Informacji Toksykologicznej, Przegląd Pediatryczny, Podyplomie):
  risk-stratified paracetamol (`> 150 mg/kg` / `10 g` standard, `6 g` high-risk
  matching Denmark, mandatory hospital override on suicide attempt, `300 mg/kg`
  3-phase i.v. NAC), adder bite (*żmija zygzakowata* — mandatory `≥ 24 h`
  hospital observation stricter than France `6 h` and Italy `8 h`, no
  incision/suction/cautery/tourniquet/folk honey), death cap (*muchomor
  sromotnikowy* — thermostable amatoxins surviving cooking/frying/drying),
  button battery (*bateria guzikowa*) and 10-country European infant-honey
  comparison, activated charcoal never delaying NAC, and Polish `"wciąż"` /
  `"nadal"` negation safety.

```sh
# Build and kernel-check all Lean proofs
(cd lean && lake build)

# Verify that every formalized constant, KiGGS row, phone number and state
# mapping matches the live JSON data files exactly
python3 lean/verify_against_json.py
```

## Review

The project was reviewed with [lenses](https://github.com/jyrkialakuijala/lenses)
by a panel of 20 generated expert viewpoints. Of the 41 confirmed findings, 30
are fixed and the rest are listed under known limits above.

## Licence

Licensed under the [Apache License, Version 2.0](LICENSE).
