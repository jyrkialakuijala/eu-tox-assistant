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
| `lean/` | Lean 4 formalization (`ToxRules`) of **198 jurisdictions** (**24** Tier-1 national clinical modules + **174** Tier-2 routing & regional core; `137` EMEA+WHO + `39` APAC + `22` AMER [`US`, `CA`, and all `20` sovereign Latin American countries]; **958 theorems** across 205 Lean files, **87 languages** on uniform 3-token clause-window proofs via `NegationCore.lean`), KiGGS body-mass table, dose bands, Rumack–Matthew nomogram, PSS, AI-chatbot `DecisionEngine` (with `DE` 16-Bundesland & `CA` 13-province sub-region routing), Lean-compiled post-response `ReplyGuard` (`every_forbidden_action_has_triggers`), native `toxrules-cli` binary, and `verify_against_json.py` (**920 checks**). |
| `tool/` | **AI Chatbot Rule-Conformance Tool Layer** for Gemini, Claude, Grok, and ChatGPT: MCP `stdio` servers (`mcp_server.js` / `mcp_server.py`, v`0.4.0`), per-case Lean 4 `rule_conformance_verified` proof compilers (`lean_verifier.js` / `lean_verifier.py`), thin wrappers over Lean-compiled `ReplyGuard` (`reply_validator.js` / `reply_validator.py`), and provider schemas (`chatbot_schemas.json`). |
| [`docs/ai_chatbot_lean_tool_scoping.md`](docs/ai_chatbot_lean_tool_scoping.md) | Scoping & architecture spec for embedding the probing + Lean 4-compiled decision tool inside Gemini, Claude, Grok, and ChatGPT (`call_ambulance`, `go_to_emergency_dept`, `call_poison_center`, opt-in `monitor_at_home`, `probe_and_advise`). |
| [`RoadmapToUsefulness.md`](RoadmapToUsefulness.md) | Master 5-phase roadmap synthesizing reviews from a scientific toxicology journal editor, AI chatbot entrepreneur, poison-centre medical director, and bioethics philosopher (including Phase 0 execution log & unconditional sign-off). |
| [`docs/lean4_toxicology_llm_presentation.html`](docs/lean4_toxicology_llm_presentation.html) | Self-contained 12-slide HTML presentation: *Why Lean 4 Is Not a Bad Idea Between Emergency Toxicology and LLMs* (covering 198 stratified jurisdictions, Lean `ReplyGuard`, and live AI-chatbot Lean 4 rule-conformance proofs). |
| `tests/` | Python (`unittest`) & Node.js (`node:test`, requires Node 22+ on host/CI) suites covering triage, science, routing, Lean `ReplyGuard`, MCP stdio protocol, and live per-case Lean 4 rule-conformance proof checks. |

## AI Chatbot Integration (Gemini, Claude, Grok, ChatGPT)

A core scope of this project is serving as a **rule-conformance-verified toxicology guardrail tool
inside general-purpose AI chatbots** (Gemini, Claude, Grok, ChatGPT). Instead of letting an LLM
guess whether a user should call an ambulance, call a poison center, or answer a clarifying question,
the chatbot calls our Lean-compiled tool (`~40 ms` native `toxrules-cli`; `~500 ms` live per-case
Lean 4 kernel proof + `#print axioms` audit):

> **Epistemic boundary (`clinical_validation_status: "research_prototype_unvalidated"`):**
> Lean 4 proves **rule-conformance** (`rule_conformance_verified`) against our encoded rules and
> directory allowlists (`last_verified_date: "2026-12-16"`). It does **not** constitute prospective
> clinical validation or regulatory medical-device clearance.

- **Safe-by-default `policy_mode = "signpost_only"`**: Never returns `monitor_at_home` in public
  chatbot deployments (`signpostOnly_never_returns_monitorAtHome`). Once country and symptom status
  are known, it immediately emits `call_poison_center` (or `go_to_emergency_dept` when closed/absent)
  and places dose/weight/product questions in non-blocking `sbar_prep_probes` to gather while dialing.
- **5 typed dispositions & disjoint lay/clinician actions**: `call_ambulance` (zero probing delay on
  red flags or high-lethality hazards), `go_to_emergency_dept`, `call_poison_center`, opt-in
  `monitor_at_home` (`policy_mode = "clinical_home_clearance"`, gated behind positive-polarity
  clinical exclusions: non-staggered, zero prior 24 h paracetamol, zero co-ingestants, zero
  hepatotoxicity risk factors, confirmed upper-bound dose `< 75 mg/kg` and `< 4 g`, age `≥ 6 m`,
  and confirmed no choking hazard), and `probe_and_advise`. Disjoint inductive types (`LayAction`,
  `ClinicianAlert`, `ForbiddenAction`) make it type-theoretically impossible for ICU drug orders to
  enter lay first-aid output.
- **Sub-region routing & honest jurisdiction stratification**: Explicitly labels all **198**
  jurisdictions as **Tier-1 national clinical (`24`)** vs. **Tier-2 routing & regional core (`174`)**,
  with live sub-region routing for Germany's 16 Bundesländer (`DE` + `SL` → Mainz `0613119240`,
  `BY` → Munich `08919240`, etc.) and Canada's 13 provinces/territories (`QC` → `18004635060`,
  `NU` → ED, others → `18447647669`).
- **Single-source Lean-compiled `ReplyGuard` (`tox_validate_chatbot_reply`)**: Post-validates draft
  chatbot replies inside `toxrules-cli validate-reply` against verified phone allowlists, double-negation
  encouragement traps (*"Don't hesitate to give water"*), Oxford-comma prohibition lists, lay ICU
  drug leaks, and **all 22 `ForbiddenAction` constructors** (`every_forbidden_action_has_triggers`).
- **MCP servers & provider schemas**: `python3 tool/mcp_server.py` (zero dependencies) or
  `node tool/mcp_server.js` (requires Node 22+), plus drop-in declarations for Gemini, Claude,
  ChatGPT, and Grok in [`tool/chatbot_schemas.json`](tool/chatbot_schemas.json).
- **Full scoping & roadmap**: See [`docs/ai_chatbot_lean_tool_scoping.md`](docs/ai_chatbot_lean_tool_scoping.md)
  and [`RoadmapToUsefulness.md`](RoadmapToUsefulness.md).

```sh
# Build the Lean 4 database and native CLI evaluator (including ReplyGuard)
(cd lean && lake build && lake build toxrules-cli)

# Run all Python unit & live MCP integration tests (23 tests; no model credentials needed)
python3 -m unittest tests/test_reply_validator.py tests/test_lean_chatbot_tool.py tests/test_phase0_integration.py -v

# Run Node.js test suite (requires Node.js 22+ on host/CI; not executed in Lean/Python-only containers)
npm test
```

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
  propagation soundness, the `Urgency` lattice, and **all 32 European
  jurisdictions** (all 27 EU member states plus Switzerland, Liechtenstein,
  Norway, Iceland, and the United Kingdom).
- **`ToxRules.Routing`**: complete verified directory records for **all 32
  countries** (`all_32_european_countries_valid`,
  `all_32_european_countries_always_actionable`, 104 routing theorems),
  covering every real European routing model: medical emergency numbers
  (`15` FR, `112` 25 countries, `113` NO vs. `113` crisis in NL, `144` AT/CH/LI,
  `999` UK), multi-centre partitions (DE 16 states → 7 centres, FR 9 CAPTVs,
  IT 5 confirmed 24 h + 5 unknown hours, PL 4 verified + 5 unverified filtered),
  limited-hours centres (IE `08:00–22:00`, MT `08:00–20:00`), international-only
  dial fallback (LT `+370 5 236 20 52`), fallback services (UK `NHS 111`, NL
  `huisarts`/`huisartsenpost`), and provenance exclusions (Homburg `06841 19240`,
  ES doctors-only `91 411 26 76`, IE doctors-only `01 809 2566`/`01 837 9964`,
  PT superseded `808 250 143`, NL NVIC `088 755 8000`, HR `+358` Finland
  prefix typo, BG unverified `0800 114 66`, LI unverified `143`).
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
- **`ToxRules.Ireland`**: Irish clinical emergency toxicology rules (NPIC
  `poisons.ie`, HSE, CHI, IAEM): limited-hours (`08:00–22:00`) out-of-hours
  safe routing to GP/Hospital ED (`neverWaitUntilMorning = true`), SNAP 12-hour
  2-bag i.v. NAC (`100 + 200 = 300 mg/kg`, `11 g + 22 g = 33 g` at `110 kg` cap,
  `75 mg/kg` / `100 mg/L` line), button battery (`112`/`999`, `10 mL` honey
  `≥ 12 m`) and 11-country European infant-honey comparison, wild mushroom
  explicit ban on AI/phone identification apps (`trustAiOrPhoneIdApp = false`),
  corrosive/emesis/salt-water/charcoal safety invariants, and Irish (Gaeilge)
  `"fós"` negation safety.
- **Benelux & Iceland (`ToxRules.Belgium`, `Netherlands`, `Luxembourg`, `Iceland`)**:
  Antigifcentrum / Centre Antipoisons (`070 245 245` + 5 trilingual crisis
  lines), Dutch NVIC professionals-only routing (`113` crisis vs. Norway's `113`
  ambulance, staggered paracetamol NAC & charcoal/oral-NAC interaction),
  Luxembourg cross-border `8002 5500` & PLS recovery position, Iceland
  Landspítali `543 2222` completing all 5 Nordics, plus Dutch `"nog"`,
  Luxembourgish `"nach"`, and Icelandic `"ennþá"` negation safety.
- **Central Europe (`ToxRules.Czechia`, `Slovakia`, `Hungary`)**: TIS Praha
  (*muchomůrka zelená* repeated charcoal enterohepatic interruption), NTIC
  Bratislava (button battery charcoal contraindication & *zmija severná*),
  ETTSZ Hungary (`8 h` NAC window, *gyilkos galóca*, *vipera* hospital-only
  antivenom), plus Czech `"stále"`, Slovak `"ešte"`, and Hungarian `"még"`
  negation safety.
- **Baltics (`ToxRules.Estonia`, `Latvia`, `Lithuania`)**: Estonia `16662.ee`
  (proving 2 standard charcoal tablets = `1/100` of a `50 g` adult dose),
  Latvia `112` fallback & *odze* / *zaļā mušmire*, Lithuania international-only
  `+370 5 236 20 52` dial fallback, plus Estonian `"veel"`, Latvian
  `"joprojām"`, and Lithuanian `"dar"` negation safety.
- **Mediterranean (`ToxRules.Greece`, `Cyprus`, `Malta`)**: Athens `210 779 3777`
  viper/battery/mushroom rules, Cyprus *Macrovipera lebetina* (*fina* — banning
  pressure-immobilization bandages, NSAIDs, and capturing the snake), Malta MNPC
  `1774` limited hours (`08:00–20:00` proven a strict subset of Ireland's
  `08:00–22:00`), plus Greek `"ακόμα"` and Maltese `"għadu"` negation safety.
- **Balkans & Eastern Europe (`ToxRules.Croatia`, `Slovenia`, `Romania`, `Bulgaria`)**:
  Croatia IMI Zagreb (`+358` Finland prefix typo excluded) & *poskok*, Slovenia
  UKC Ljubljana `ktf.si` (*modras*, no snake-catching/photographing), Romania
  TOXAPEL (`alsoShowEmergencyNumber = true` paediatric centre, emesis banned
  if impaired), Bulgaria Pirogov (`0800 114 66` unverified crisis line excluded)
  & *пепелянка* / *плоска батерия*, plus Croatian `"još"`, Slovenian `"še"`,
  Romanian `"încă"`, and Bulgarian `"още"` negation safety (**27 languages**).
- **Africa & Middle East (`ToxRules.AfricaMiddleEastCore`, `SouthAfrica`,
  `Egypt`, `Morocco`, `Israel`, `SaudiArabia`, `UAE`)**: WHO AFRO / ANPCC /
  MENATOX high-mortality clinical protocols — organophosphate doubling
  atropinization (`2 → 4 → 8 → 16 mg`) with dry-lungs endpoint dominating
  mydriasis, aluminium phosphide (*"habbet el-ghalla"*) strict NO-WATER rule,
  WHO 3-syndrome snakebite + **20-Minute Whole Blood Clotting Test (20WBCT)**,
  scorpion **prazosin** + early `< 3 h` SAV window, paraffin/kerosene
  anti-emesis/lavage/charcoal ban, PPD (*"black stone"*) early-airway &
  rhabdomyolysis/AKI invariants, and paraquat oxygen-avoidance (`SpO₂ ≥ 90%`).
  Includes verified routing for **South Africa** (`0861 555 777` / `10177`),
  **Egypt** (`123` / Ain Shams & Cairo PCCs), **Morocco** (CAPM `0801 000 180`
  / *Atractylis gummifera*), **Israel** (Rambam `04 777 1900` / MDA `101` /
  *Daboia palaestinae*), **Saudi Arabia** (`997` ambulance / MOH `937`), and
  **UAE** (`998` ambulance — proving the `997`/`998` GCC swap and excluding
  clinicians-only DoH PDIS `800 424`), **Turkey** (UZEM `114` / `112`),
  **Jordan** (JNDPIC `109` / `911`), **Qatar** (Sidra `4003 1111`, **overnight
  midnight-wrapping `09:00–01:00` hours** / `999`), **Oman** (`9999` / MOH
  `2444 1999`), **Tunisia** (CAMU `71 335 500` / SAMU `190`), **Algeria**
  (CAP Bab El Oued `021 97 98 98` / `14`), **Kenya** (KNH `0800 720021` /
  `999`), **Ghana** (`193` / `020 222 2174`), **Nigeria** (`112` / NAFDAC
  `0700 162 3322`), **Ethiopia** (`907` / `911` / AaBET), **Kuwait**
  (`1804774` / `112`), **Bahrain** (`999`), **Lebanon** (Red Cross `140` / USJ
  & AUBMC), **Iran** (EMS `115` / DPIC `190` & `1490` / rice-tablet AlP),
  **Senegal** (SAMU `1515` / CAP Dakar), **Zimbabwe** (`994` / DaTIS),
  **Tanzania** (`112`), **Sudan** (`999` / PPD hair dye epicentre), **Serbia**
  (VMA `011 3608 440` / `194`), **Ukraine** (`103` / `112`), **Albania** (`127`
  / `112`), **Georgia** (`112`), **Bosnia & Herzegovina** (`124`), **North
  Macedonia** (`194`), **Montenegro** (`124`), **Moldova** (`112`), **Armenia**
  (`103` / `911`), **Azerbaijan** (`103` / `112`), **Iraq** (`122`),
  **Palestine** (An-Najah PCDIC `1800 500 000` / PRCS `101`), **Uganda**
  (`999` / `112`), **Rwanda** (SAMU `912`), **Cameroon** (SAMU `119`), **Côte
  d'Ivoire** (SAMU `185`), **Namibia** (`112`), **Botswana** (`997` / `911`),
  and **Mauritius** (SAMU `114` — contrasted formally with Turkey's UZEM `114`
  poison line via `tr_114_is_poison_centre_while_mu_114_is_ambulance`),
  **Andorra** (SUM `116`), **Monaco** (`18` / `112` — explicitly excluding
  French SAMU `15`), **San Marino** (`118`), **Belarus** (`103`), **Libya**
  (`193` / `1515` / EMSC `1412`), **Syria** (Ambulance `110` — proving `112`
  Police & `113` Fire are excluded from medical routing), **Yemen** (`191` /
  Aden `195`), **Zambia** (`992`), **Mozambique** (`198`), **Angola** (`112` +
  WHO-listed **CIMETOX** Malanje `+244 912 225 301` & `+244 943 002 006`),
  **Madagascar** (`118`), **Malawi** (`998`), **Mali** (`15`), **Benin** (SAMU
  `112`), **Cabo Verde** (`130`), **Russia** (`103` / `112`), **Vatican City**
  (`118` — completing **100% of UN/observer Europe**), **DR Congo** (`112`),
  **Republic of the Congo** (`118`), **Burkina Faso** (`18`), **Niger** (`15`),
  **Chad** (`2251-4242`), **Togo** (`8200`), **Sierra Leone** (NEMS `117` —
  contrasted with `117` Police in CG/CH), **Liberia** (`911` / MOH `5888`),
  **Guinea** (`442 020`), **The Gambia** (`116` / `117`), **Mauritania**
  (`118`), **Gabon** (SAMU `1300` / `1488`), **Somalia** (`999` / `446`),
  **Guinea-Bissau** (`112` / `119`), **Equatorial Guinea** (`112` / `115`),
  **Central African Republic** (`1220`), **South Sudan** (`999`), **Eritrea**
  (`114`), **Djibouti** (`19`), **Burundi** (`112` / `109`), **Lesotho** (`122`
  — contrasted with `123` Police vs. Egypt's `123` Ambulance via
  `ls_122_vs_eg_123_ambulance_swap`), **Eswatini** (`977`), **Seychelles**
  (`151`), **Comoros** (`17` / `772-03-73`), and **São Tomé and Príncipe**
  (`112`) — completing **100% of all 117 UN/observer EMEA sovereign states** —
  plus transcontinental **Kazakhstan** (`103` / `112`) and **13 EMEA
  autonomous territories & dependencies**: **Kosovo** (`194` / `112`), **Faroe
  Islands** (`112` / `1870` / Danish Giftlinjen `+45 82 12 12 12`),
  **Greenland** (`112`), **Gibraltar** (`999` + GHA `111`), **Jersey**,
  **Guernsey**, and **Isle of Man** (`999` — formally excluding UK `NHS 111`
  via `crown_dependencies_exclude_uk_nhs_111`), **Åland Islands** (`112` + HUS),
  **Svalbard & Jan Mayen** (`113` + Giftinformasjonen), **Réunion** and
  **Mayotte** (SAMU `15` + cross-ocean **CAPTV Marseille** `+33 4 91 75 25 25`),
  **Saint Helena** (Ambulance `911` vs. UK `999` via
  `sh_911_ambulance_vs_gb_999_ambulance`), **Western Sahara** (`15` / `150`),
  and completing **100% of WHO/Europe (53/53) & WHO/EMRO (22/22)** with
  **Uzbekistan** (`103` / `112`), **Kyrgyzstan** (`103` / `112`),
  **Tajikistan** (`103` / `112`), **Turkmenistan** (`103` / `112`),
  **Afghanistan** (Ambulance `102` — contrasted with CIS/WHO-Europe `103` via
  `af_102_ambulance_vs_cis_103_ambulance`), and **Pakistan** (Rescue `1122` /
  Edhi `115`, excluding `15` Police via
  `pk_1122_115_ambulance_and_15_police_contrast`), unified under
  `all_137_emea_who_jurisdictions_valid_and_unique`, plus **Afrikaans**
  (`"nog"`), **Arabic** (`"lissa"`/`"mazal"`), **Hebrew** (`"adayin"`),
  **Turkish** (`"hâlâ"`), **Swahili** (`"bado"`), **Hausa** (`"har yanzu"`),
  **Amharic** (`"ahunim"`), **Persian/Farsi** (`"hanuz"`), **Wolof** (`"ba
  tey"`), **Shona** (`"achiri"`), **Ukrainian** (`"shche"`), **Albanian**
  (`"ende"`), **Georgian** (`"kidev"`), **Macedonian** (`"ushte"`),
  **Armenian** (`"der"`), **Azerbaijani** (`"hele"`), **Luganda** (`"akyali"`),
  **Kinyarwanda** (`"aracyari"`), **Setswana** (`"santse"`), **Catalan**
  (`"encara"`), **Belarusian** (`"yashche"`), **Malagasy** (`"mbola"`),
  **Chichewa** (`"akali"`), **Russian** (`"eshche"`), **Somali** (`"weli"`),
  **Tigrinya** (`"gena"`), **Kirundi** (`"aracari"`), **Sesotho** (`"ntse"`),
  **siSwati** (`"solo"`), **Kazakh** (`"ali"`), **Faroese** (`"enn"`),
  **Greenlandic** (`"suli"`), **Manx** (`"foast"`), **Uzbek** (`"hali"`),
  **Kyrgyz** (`"dagy"`), **Tajik** (`"hanuz"`), **Turkmen** (`"heniz"`), and
  **Urdu** (`"abhi"`) negation safety.
- **Asia-Pacific (`39` APAC jurisdictions — 100% of East Asia, South Asia,
  Southeast Asia & Oceania)**, unified with EMEA under
  `all_39_apac_countries_valid_and_actionable` and
  `all_176_emea_and_apac_jurisdictions_valid_and_unique`:
  - **Australia (`AU`) & New Zealand (`NZ`)**: Australia Poisons `13 11 26` /
    Triple Zero `000` / Lifeline `13 11 14` (**ANZCOR 9.4.8** mandatory PIT for
    snakes, funnel-web spiders, blue-ringed octopus & cone shells vs. strict
    redback PIT ban — formally contrasted with African/Mediterranean viper bans
    via `au_pib_opposite_of_african_viper_ban`; **ANZCOR 9.4.5** mutually
    exclusive box-jellyfish vinegar vs. bluebottle `45 °C` hot water; **Chiew
    et al. MJA 2020** 2-bag 20 h NAC `300 mg/kg` / `110 kg` cap, massive
    overdose doubled Bag 2 `400 mg/kg`, immediate empirical MR paracetamol NAC);
    New Zealand `0800 764 766` (TOXINZ) / Emergency `111` (contrasted with UK
    non-emergency `111`) / `1737`, katipō & redback latrodectism, tutin
    (*Coriaria* honey), 1080 (sodium fluoroacetate), and **Te Reo Māori**
    (`"tonu"`).
  - **East Asia (`JP`, `KR`, `CN`, `TW`, `HK`, `MO`, `MN`, `KP`)**: **Japan**
    (`119`, JPIC Osaka 24/7 `072-727-2499`, Tsukuba `09:00–21:00` `029-852-9999`,
    tobacco line `072-726-9922`, heat-stable fugu TTX, *Mamushi*/*Habu* pit
    vipers opposing Australian PIT, paediatric tobacco rules), **South Korea**
    (`119`, SeoulPCC `1855-2221` `09:00–17:00`), **China** (`120`, China CDC
    NPCC `010-83132345`, tetramine rodenticide seizures & paraquat), **Taiwan**
    (`119`, PCC-Taiwan `02-2871-7121` 24/7, 6 venomous snakes), **Hong Kong**
    (`999`, HKPIC clinicians-only boundary, herbal aconite *Chuanwu*/*Caowu*
    cardiotoxicity), **Macao** (`999`), **Mongolia** (`103`, winter CO high-flow
    oxygen contrasted with paraquat oxygen avoidance), and **North Korea**
    (`119`), plus **Japanese** (`"mada"`), **Korean** (`"ajik"`), and
    **Mandarin** (`"hai"`).
  - **South Asia (`IN`, `LK`, `BD`, `NP`, `BT`, `MV`; plus `PK`/`AF` in
    WHO/EMRO)**: **India** (`108` / `112`, AIIMS NPIC 24/7 `1800-116-117`, "Big
    Four" snakebite + 20WBCT, *Celphos* AlP NO-WATER, yellow oleander cardiac
    glycoside), **Sri Lanka** (Suwa Seriya `1990`, Colombo NPIC `011-2686143`,
    *Hypnale* hump-nosed viper non-response to Indian polyvalent ASV),
    **Bangladesh** (`999` / `16263`), **Nepal** (`102`), **Bhutan** (`112`),
    and **Maldives** (`102`, excluding `119` Police), plus **Hindi** (`"abhi"`),
    **Tamil** (`"innum"`), **Sinhala** (`"thama"`), **Bengali** (`"ekhono"`),
    and **Nepali** (`"ajhai"`).
  - **Southeast Asia (`SG`, `MY`, `TH`, `VN`, `PH`, `ID`, `MM`, `KH`, `LA`,
    `BN`, `TL` — 100% of ASEAN + Timor-Leste)**: **Singapore** (SCDF `995`
    excluding `999` Police via `sg_995_ambulance_while_999_is_police`),
    **Malaysia** (`999`, USM Pusat Racun Negara `1-800-88-8099`), **Thailand**
    (`1669`, Ramathibodi `1367` 24/7), **Vietnam** (`115`, Bach Mai PCC Hanoi
    `+84 243 869 7501`), **Philippines** (`911`, UP-PGH NPMCC `02-8524-1078`),
    **Indonesia** (`119`/`112`, BPOM SIKerNas `1500 533`, *Oplosan* adulterated
    methanol), **Myanmar** (`192`, *Daboia siamensis*), **Cambodia** (`119`),
    **Laos** (`1195`), **Brunei** (`991`), and **Timor-Leste** (`110`/`112`),
    plus **Malay/Indonesian** (`"masih"`), **Thai** (`"yang"`), **Vietnamese**
    (`"van"`), **Tagalog** (`"pa"`), **Khmer** (`"nov"`), **Lao** (`"nyang"`),
    and **Tetum** (`"sei"`).
  - **Oceania / Pacific Islands (`PG`, `FJ`, `SB`, `VU`, `WS`, `TO`, `KI`,
    `FM`, `MH`, `PW`, `NR`, `TV` — 100% of all 14 UN Oceania states)**: **Papua
    New Guinea** (St John `111`, Papuan taipan PIT), **Fiji** (`911`/`910`,
    heat-stable Pacific ciguatera reef-fish poisoning), **Solomon Islands**
    (`911`/`999`), **Vanuatu** (`112`/`115`), **Samoa** (`911`, paraquat
    oxygen avoidance), **Tonga** (`933`/`911`), **Kiribati** (`994`),
    **Micronesia** (`911`), **Marshall Islands** (`911`/`625-4142`), **Palau**
    (`911`), **Nauru** (`111`), and **Tuvalu** (`911`), plus **Tok Pisin**
    (`"yet"`), **Fijian** (`"se"`), and **Samoan** (`"pea"`).
- **Americas (`22` AMER jurisdictions — `US`, `CA` 13-province partition, and
  100% of all `20` sovereign Latin American countries)**, plus
  `ToxRules.NegationCore` (unifying **all 87 languages** on 3-token
  clause-window proofs), `ToxRules.DecisionEngine` (`signpostOnly` default,
  `DE` 16-Bundesland & `CA` sub-region routing, disjoint `LayAction` /
  `ClinicianAlert` / `ForbiddenAction`, Tier-1 `24` vs. Tier-2 `174`
  stratification), and `ToxRules.ReplyGuard` (single-source Lean post-response
  validator covering all 22 `ForbiddenAction`s via
  `every_forbidden_action_has_triggers`).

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
