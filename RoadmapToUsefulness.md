# Roadmap to Usefulness

> **North Star:** Turn `european-toxicology-assistant` (`ToxRules`) from a formally verified research prototype into **live, clinically trusted, sub-50 ms toxicology safety infrastructure** embedded inside the AI chatbots people actually open during a poisoning emergency (**Gemini, Claude, Grok, ChatGPT, and telehealth bots**)—without flooding public poison centres, laundering liability, or enclosing life-saving public-health knowledge.

This roadmap synthesizes four independent reviews of the repository:
1. **Scientific Journal Editor** (*European Toxicology Findings*) — clinical rigor, formal-to-data fidelity, and scope honesty.
2. **AI Chatbot Entrepreneur** — distribution, latency, conversational UX drop-off, B2B wedge, and unit economics.
3. **Practicing Clinical Toxicologist / Poison Centre Medical Director** — real-world triage workflows, epidemiology, alarm fatigue, and institutional governance.
4. **Applied Ethics & Bioethics Philosopher** — epistemic humility, moral responsibility, distributive justice, global health equity, and crisis privacy.

---

## 1. Honest Baseline: What Exists Today vs. What Is Missing

### Already Built & Verified
- **Formal Lean 4 Rule Base (`lean/ToxRules/`):** `949` kernel-checked theorems across `202` files (`0` `sorry`, `0` custom axioms, audited via `#print axioms`), covering **198 jurisdictions** across EMEA+WHO (`137`), APAC (`39`), and AMER (`22`: US, CA, and all 20 Latin American countries) plus **87 languages** of `"still" ≠ "not"` negation safety.
  - **Honest Depth Stratification:** ~`22` **Tier-1** countries have deep, primary-source national clinical protocols (e.g., `FI`, `UK`, `SE`, `NO`, `DK`, `FR`, `IT`, `ES`, `PT`, `PL`, `IE`, `AU`, `NZ`, `JP`, `US`, `CA`, `BR`, `MX`, `CL`, `CO`); the remaining ~`176` **Tier-2** jurisdictions formalize verified emergency/poison-centre routing paired with shared regional clinical cores (`AfricaMiddleEastCore`, `Fiji`, `Canada`, `Chile`).
- **Exact Quantitative Science:** Rational arithmetic (`Q`) and worst-case interval propagation over RKI KiGGS pediatric weight centiles (`DoseAssessment.lean`, `science/dose_assessment.js`), molar↔mass unit conversions (`µmol/L` vs. `µg/mL`), and Rumack–Matthew nomogram lines.
- **Proof-Carrying Chatbot Prototype (`tool/`):**
  - Native compiled Lean 4 CLI (`lean/.lake/build/bin/toxrules-cli`, `~45 ms` latency).
  - Live per-case Lean 4 kernel theorem compilation (`lake env lean` + `#print axioms`, `~500 ms`).
  - Zero-dependency local MCP `stdio` servers (`tool/mcp_server.py`, `tool/mcp_server.js`), provider schemas (`tool/chatbot_schemas.json`), and `10/10` passing end-to-end tests (`tests/test_lean_chatbot_tool.py`).

### Why It Is Not Yet Clinically Useful in the Real World
1. **Local-only runtime:** No consumer or SaaS chatbot team will install `elan`/Lean 4 locally to run a `stdio` MCP script.
2. **Incomplete `monitor_at_home` clinical gates:** `DecisionEngine.lean` clears acute paracetamol `< 75 mg/kg` & `< 4 g` without yet gating on staggered/prior 24 h paracetamol, co-ingestants, neonates `< 6 months`, or hepatotoxicity risk factors.
3. **Unverified LLM extraction & rendering gap:** Lean verifies `ClinicalCase → CertifiedAdvice`, not what the LLM extracts upstream or writes downstream.
4. **Mixed layperson vs. clinician actions:** `mandatoryActions` currently mixes lay first aid (*move to fresh air*) with hospital orders (*atropine titrated to dry lungs*, *benzodiazepines first-line*).
5. **No clinician adjudication, shadow-mode data, or freshness SLAs:** Only 32 European countries are cross-checked against `data/poison_centres.json`; the other 166 lack per-entry verification expiry dates and named national clinical maintainers.
6. **Regulatory & epistemic risk:** Offering `monitor_at_home` pushes the system into EU MDR Class IIa/IIb / FDA SaMD, and labeling verdicts *"mathematically proven safe"* risks inducing dangerous automation bias.

---

## 2. Core Strategic Decision: Build Guardrail Infrastructure, Not a B2C App

- **Do NOT compete as a standalone consumer poisoning website (`web/`):** Poisoning is a rare, high-panic event with zero habit loop. Users already ask ChatGPT, Gemini, Claude, Grok, or Google at 03:00. Keep `web/` purely as an open reference/demo UI.
- **DO build "Open-Core Clinical Toxicology Guardrails" for AI chatbots & poison-centre handoffs:**
  - **Open Public Good (Apache 2.0 / CC-BY forever):** The Lean 4 rules, 198-jurisdiction directory, clinical benchmark, and reference verifier remain permanently open so hospitals, ministries of health, NGOs, and researchers can inspect and use them freely.
  - **Sustainable Enterprise Layer:** Monetize hosted high-availability Remote MCP/REST APIs, continuous AI-lab red-teaming/compliance audits, and integration engineering—with reciprocity flowing back to partner poison centres.

---

## 3. Seven Cross-Disciplinary Blockers & Exact Fixes

| # | Blocker | Raised By | Concrete Fix |
|---|---|---|---|
| 1 | `monitor_at_home` misses RSTI, co-ingestants, neonates `< 6 m`, liver risk factors, and choking | *ETF* Editor & Toxicologist | Add all missing clinical gates in `DecisionEngine.lean` AND gate the entire feature behind `policy_mode = "signpost_only"` (default OFF). |
| 2 | Lay chatbots could parrot ICU drug orders (*atropine*, *fomepizole*) to panicked parents | *ETF* Editor & Toxicologist | Split `CertifiedAdvice` into `lay_first_aid_actions` vs. `clinician_handoff_alerts` (Pre-Call SBAR Card). |
| 3 | Prompt-only contracts drift ~1–3% under emotional user pushback | Entrepreneur & Toxicologist | Ship a deterministic `< 5 ms` negation-aware post-validator (`tox_validate_chatbot_reply`) checking phone allowlists and forbidden-action contradictions. |
| 4 | Local `stdio` MCP + Lean toolchain blocks real chatbot adoption | Entrepreneur | Ship one stateless Docker image exposing Remote MCP (Streamable HTTP) + REST, with `< 15 ms` compiled `toxrules-cli` sync path + async Lean proof receipts. |
| 5 | `signpost_only` risks flooding public poison centres with trivial calls | Toxicologist & Bioethicist | Pair Day-1 `signpost_only` with the Pre-Call SBAR Card (cutting nurse call time) and run a Phase-3 prospective concordance study to unlock safe low-risk home guidance. |
| 6 | GeoIP fails for roaming international travelers; 7-question forms cause UX drop-off | Entrepreneur & Toxicologist | Auto-inject location with a 1-tap traveler override banner; use multimodal **product-label photo OCR** (never wild mushroom/snake AI photo ID!); group probes into max 2 turns. |
| 7 | Calling proofs *"mathematically proven safe"* creates automation bias & hides Tier-1 vs. Tier-2 depth | *ETF* Editor & Bioethicist | Relabel as **`rule_conformance_verified`** (conditional on accurate inputs & active local services) and report Tier-1 vs. Tier-2 coverage transparently everywhere. |

---

## 4. Phased Roadmap to Real-World Usefulness

### Phase 0 — Clinical Safety & Engine Hardening *(Weeks 1–3 · Pure Engineering, Zero External Blockers)*
**Goal:** Close every P0 clinical, technical, and epistemic flaw already identified in the codebase.

- **Deliverables:**
  1. **Harden `lean/ToxRules/DecisionEngine.lean`:**
     - Add `PolicyMode` (`signpostOnly` default vs. `clinicalHomeClearance`).
     - Tighten `canMonitorAtHome` for `paracetamolAcute` with explicit gates: `isSingleAcuteNotStaggered = some true`, `noPriorParacetamol24h = some true`, `noCoIngestants = some true`, `noHepatotoxicityRiskFactors = some true`, `doseIsConfirmedUpperBound = some true`, and `patientAgeMonths ≥ 6`. Add `noChokingOrAirwayHazard = some true` for `benignVerifiedHousehold`.
     - Split `mandatoryActions` into `layFirstAidActions` and `clinicianHandoffAlerts`.
     - Auto-derive regional defaults from `countryCode` (e.g., `AU`/`PG` snakebite defaults to ANZCOR PIT unless explicitly ruled out; `US`/`BR`/`IN` default to pit-viper/viper PIT ban).
     - Update all safety theorems and `#print axioms` audit (`0` `sorry`, `0` custom axioms).
  2. **Deterministic Post-Response Validator (`tool/reply_validator.py` & `.js` + MCP tool `tox_validate_chatbot_reply`):**
     - Verifies in `< 5 ms` that every phone-like digit sequence in a drafted chatbot reply belongs to `allowed_phone_numbers_only`.
     - Uses clause-bounded negation checking (mirroring `Triage.lean`) so *"Do **not** give water"* passes while *"Give a glass of water"* is blocked for AlP.
     - Verifies disposition floor preservation and forbids leaking `clinician_handoff_alerts` into lay directives.
  3. **Epistemic & Tier Transparency:**
     - Rename `kernel_certified` → `rule_conformance_verified` with explicit `verification_scope` caveat (*"Confirms conformance to encoded [Country] protocol version X, conditional on accurate caller inputs"*).
     - Add `jurisdiction_tier` (`tier1_national_clinical` vs. `tier2_routing_and_regional_core`) and `last_verified_date` fields to directory lookups.
  4. **Unify All 87 Languages:** Refactor the remaining set-membership negation proofs (`Haiti.lean`, `Paraguay.lean`, `Peru.lean`, etc.) onto a single shared parameterized 3-token clause-window function (`clauseNegatorIn`).
- **Exit Criteria:** `lake build` + `lake build toxrules-cli` pass with 0 warnings/errors; all P0 safety theorems proved with standard Lean axioms; unit tests cover every new paracetamol exclusion and post-validator adversarial case.

---

### Phase 1 — Clinician-Adjudicated Global Toxicology LLM Benchmark *(Months 1–3 · Zero-Liability Wedge)*
**Goal:** Establish undeniable scientific credibility and create immediate demand among frontier AI safety teams—with zero clinical deployment liability.

- **Deliverables:**
  1. **Clinical Adjudication Panel:** Recruit 3–5 board-certified clinical toxicologists (spanning Europe/EAPCCT, North America/ACMT-CAPCC, APAC, and Latin America) to review and co-author the benchmark cases.
  2. **Epidemiologically Weighted Case Suite (250–300 cases):**
     - **~75–80% bread-and-butter real poison-centre volume:** pediatric household ingestions, staggered & acute paracetamol, polypharmacy/psychiatric overdoses, cardiovascular drugs (beta-blockers, CCBs), sulfonylureas, cleaning products, CO, ethanol/toxic alcohols.
     - **~20–25% lethal cross-border inversions & traps:** AU elapid PIT vs. US/BR/IN viper PIT ban, Canadian `µmol/L` vs. US `µg/mL`, `< 12 m` button battery honey, normoxic paraquat O₂ ban, AlP NO-WATER, police-vs-ambulance number swaps, after-hours poison centres, and multilingual `"still" ≠ "not"`.
     - **Public + Private Split:** 100 public illustrative cases + 150–200 private held-out rotating cases to prevent prompt overfitting.
  3. **Automated Lean-Backed Grading Harness:** Run Gemini, Claude, ChatGPT, and Grok across all cases (single-turn and multi-turn adversarial pushback like *"are you sure I can't just wait until morning?"*) and publish findings in *Clinical Toxicology* or *European Toxicology Findings*.
- **Exit Criteria:** Peer-reviewed manuscript submitted with clinician co-authors; reproducible benchmark harness running in CI; first AI-lab safety team evaluations completed.

---

### Phase 2 — Hosted Remote MCP, Stateless REST API & Pre-Call SBAR Flow *(Months 2–4)*
**Goal:** Make integration trivial for Gemini, Claude, Grok, ChatGPT, and telehealth engineering teams—zero local Lean installation required.

- **Deliverables:**
  1. **Single Stateless Container (`Dockerfile`):**
     - Pre-built native `toxrules-cli` worker pool (**`< 15 ms` p99** synchronous evaluation).
     - Precompiled `.olean` cache for **asynchronous per-case Lean 4 proof receipts** (`~500 ms` background job returning a zero-PII receipt ID, typed case/verdict, axiom audit, and git SHA; synchronous option available for B2B audit callers).
     - Exposes **Remote MCP (Streamable HTTP)** + **REST** (`POST /v1/evaluate`, `POST /v1/validate-reply`, `GET /v1/jurisdictions/{iso}`, `GET /v1/receipts/{id}`).
  2. **Conversational UX Upgrades:**
     - **Traveler-Aware Jurisdiction Banner:** Accept optional GeoIP/locale/clock headers, auto-populate country & opening hours, and render an explicit 1-tap override (*"Using Finland: 112 / 0800 147 111 — tap if travelling"*). Always confirm physical location for bites/stings.
     - **Multimodal Product-Label Intake:** Support structured label/ingredient extraction from user bottle photos while hard-blocking AI photo identification of wild mushrooms, snakes, and plants.
     - **Dual-Audience Pre-Call SBAR Handoff Card:** Clean structured card the caller can read to the poison-centre nurse or show at triage (exact product, worst-case `mg/kg` interval, SI↔mass conversion, time elapsed, regional guideline citation—no lay ICU drug orders).
  3. **Strict Zero-PII Privacy Architecture:** No raw user chat text, IP addresses, or identifiers stored in logs or proof receipts.
- **Exit Criteria:** Live hosted sandbox reachable via Remote MCP from Claude/Gemini/ChatGPT; `< 50 ms` p99 on `/v1/evaluate`; load-tested to 100 req/s; independent security & privacy audit verifying zero PII retention.

---

### Phase 3 — Academic Poison-Centre Shadow-Mode Concordance Study *(Months 4–9)*
**Goal:** Generate real prospective clinical evidence and build sustainable clinical maintenance—starting with **one** respected poison centre rather than chasing 198 MOUs at once.

- **Deliverables:**
  1. **Single-Centre Academic Co-Design Pilot:** Partner with one university-affiliated poison centre (e.g., EAPCCT or CAPCC/US academic centre) under IRB/ethics approval.
  2. **Retrospective + Shadow-Mode Concordance (≥ 1,000 anonymized real cases):**
     - Compare `LLM + ToxRules` dispositions and SBAR summaries against blinded board-certified specialist poison-information nurses/toxicologists.
     - Measure four primary endpoints:
       1. **Critical under-triage (false-negative) rate** (target: `0%` on red flags and high-lethality hazards).
       2. **Over-triage / poison-centre flooding ratio** (especially comparing `signpost_only` vs. validated low-risk guidance).
       3. **LLM extraction fidelity** (how often the LLM mis-extracts dose, weight, MR formulation, or co-ingestants from real caller transcripts!).
       4. **Nurse intake time savings** when callers arrive with a Pre-Call SBAR Card.
  3. **Living 198-Jurisdiction Registry (`data/world_poison_centres.json`):**
     - Unify all 198 jurisdictions into a single machine-readable JSON registry cross-verified against `Routing.lean` in CI (`verify_against_json.py`).
     - Add `clinical_maintainer`, `primary_source_url`, `last_verified_date`, and automatic **12-month expiry warnings** (`verified = false` fallback when stale!).
     - Expand Tier-1 deep clinical coverage intentionally toward high-mortality Global South settings (in partnership with WHO INTOX / RETOXLAC / ANPCC / APAMT clinicians), including rural harm-reduction protocols where ambulance response is unavailable.
- **Exit Criteria:** Completed concordance study submitted for peer-reviewed publication; empirical measurement of the LLM extraction error rate; ≥ 10 Tier-1 countries with signed named clinical maintainers and live 12-month freshness tracking.

---

### Phase 4 — Regulated Clinical Clearance & Global Public-Good Governance *(Months 9–18+)*
**Goal:** Unlock validated low-risk home guidance safely where legally permitted, while locking in permanent open-science governance.

- **Deliverables:**
  1. **Regulatory Quality Management System (Only If Enabling `clinical_home_clearance`):**
     - ISO 13485 QMS, IEC 62304 software lifecycle documentation, EU MDR (2017/745) Rule 11 clinical evaluation report, and/or FDA SaMD pre-submission package—using the Phase-3 concordance data as clinical evidence.
     - Expand validated quantitative `assessIngestion` home-observation rules beyond paracetamol (ibuprofen, iron elemental mg/kg, aspirin, common antihistamines) **only** with clinical toxicologist sign-off per substance.
  2. **Open-Core Governance & Reciprocity Charter:**
     - Place the core `ToxRules` Lean 4 library, 198-jurisdiction directory, and public benchmark under permanent open-source stewardship (Apache 2.0 / CC-BY) with an advisory board of practicing clinical toxicologists and bioethicists.
     - Contractually require commercial AI-lab licensees to: (a) retain clinical governance accountability (no liability laundering), (b) display honest rule-conformance framing, and (c) fund open directory maintenance & partner poison-centre research.

---

## 5. Non-Negotiable Red Lines (Never Compromise)

1. **Zero red-flag delay:** Any active red flag or high-lethality hazard ALWAYS produces `call_ambulance` immediately with zero probing delay.
2. **No unvalidated home clearance:** `monitor_at_home` stays OFF (`policy_mode = "signpost_only"`) for public/B2B chatbots until prospective clinical concordance and regulatory sign-off are complete.
3. **Medical-vs-police separation:** Never route medical emergencies or self-harm crises to police numbers, and never perform covert non-consensual emergency dispatch.
4. **Zero-PII crisis privacy:** Raw user messages and caller identities are never stored, logged, or used for model training by the guardrail layer.
5. **No AI photo ID for wild mushrooms, snakes, or plants:** Multimodal vision is restricted to printed product/medication labels.
6. **Epistemic honesty:** Always label Lean checks as *rule-conformance verification*, never *"proven clinically safe."*
7. **Survival knowledge stays open:** Emergency numbers, opening hours, and life-saving contraindications are never paywalled.

---

## 6. How We Will Know It Is Actually Useful

| Dimension | Concrete Milestone |
|---|---|
| **Clinical Safety** | `0%` false-negative under-triage on red flags & high-lethality exposures across ≥ 1,000 shadow-mode poison-centre cases; `0` unverified phone numbers emitted. |
| **Operational Value** | Measurable reduction in poison-centre nurse intake time via Pre-Call SBAR Cards without increasing low-acuity call hold times. |
| **Platform Adoption** | Live Remote MCP / REST guardrail integrated in ≥ 1 frontier chatbot or regulated telehealth triage flow (`< 50 ms` p99 sync, `100%` async Lean proof receipts). |
| **Scientific Impact** | Peer-reviewed publication of both the clinician-adjudicated Global Toxicology LLM Benchmark and the single-centre concordance study. |
| **Global Equity** | Machine-readable, freshly maintained 198-jurisdiction open directory with named clinical maintainers and actionable low-resource harm-reduction guidance. |

---

## 7. Phase 0 Execution Log & Design Notes

### Task 0.1 — Hardening `DecisionEngine.lean` & `ToxRulesCli.lean` *(Completed)*
- **What changed:**
  - Introduced `PolicyMode` (`signpostOnly` default vs. opt-in `clinicalHomeClearance`) and proved `signpostOnly_never_returns_monitorAtHome` — guaranteeing that no input can trigger home observation in general chatbot deployments unless explicitly opted in.
  - Hardened `canMonitorAtHome` with every clinical exclusion flagged by *European Toxicology Findings* and our clinical toxicologist review: single acute non-staggered ingestion, zero prior paracetamol within 24 h, zero co-ingestants, zero hepatotoxicity risk factors, confirmed upper-bound dose, `patientAgeMonths ≥ 6` (blocking neonates), and `noChokingOrAirwayHazard = some true` for benign household items (`monitorAtHome_paracetamol_strictly_subtoxic`, `monitorAtHome_benign_requires_no_choking`).
  - Split `mandatoryActions` into `layFirstAidActions` vs. `clinicianHandoffAlerts` and proved `lay_actions_never_contain_hospital_drug_orders` across all 18 hazard classes so panicked parents are never handed IV atropine, fomepizole, or benzodiazepine orders as lay instructions.
  - Changed `isAustralianOrPngElapid` from `Bool` to `Option Bool` (`none` default) and proved `au_and_pg_snakebite_auto_derive_pit`: even when an LLM omits the species flag, `AU` and `PG` snakebites automatically mandate ANZCOR PIT while `US`, `BR`, and `IN` automatically forbid PIT.
  - Added explicit `JurisdictionTier` (`tier1_national_clinical` [24 deep modules] vs. `tier2_routing_and_regional_core` [174 modules]) to both `CertifiedAdvice` and `toxrules-cli lookup` / `list-jurisdictions`.
- **Thoughtful design observation (UX × Safety synergy):**
  - Tightening `monitorAtHome` added 4 new exclusion checks for paracetamol (`priorParacetamol24hAndStaggered`, `coIngestantsAndLiverRisk`, `doseUpperBoundConfirmation`, `patientAgeMonths`). Crucially, we gated those extra probes inside `computeRequiredProbes` so they are **only asked in `clinicalHomeClearance` mode**—meaning `signpostOnly` deployments keep Turn 1 intake short (symptoms + max dose + weight) while `clinicalHomeClearance` deployments never silently bypass a single clinical exclusion!
- **Next up (Task 0.2):** Build the deterministic, clause-bounded negation-aware post-response validator (`tool/reply_validator.py` & `.js`), update `tool/lean_verifier.*` and MCP servers to the Phase 0 schema with honest `rule_conformance_verified` labeling, and expose `tox_validate_chatbot_reply`.

### Task 0.2 — Negation-Aware Post-Response Validator, Epistemic Relabeling & MCP Parity *(Completed)*
- **What changed:**
  - Built deterministic `< 5 ms` post-response validators in both Python ([tool/reply_validator.py](tool/reply_validator.py)) and Node.js ([tool/reply_validator.js](tool/reply_validator.js)) and exposed **`tox_validate_chatbot_reply`** in [tool/mcp_server.py](tool/mcp_server.py), [tool/mcp_server.js](tool/mcp_server.js), and [tool/chatbot_schemas.json](tool/chatbot_schemas.json).
  - Updated [tool/lean_verifier.py](tool/lean_verifier.py) and [tool/lean_verifier.js](tool/lean_verifier.js) to full Phase 0 parity: `policy_mode` (`signpost_only` default), all new paracetamol/choking gates, `lay_first_aid_actions` vs. `clinician_handoff_alerts`, `jurisdiction_tier`, and honest epistemic labeling (`rule_conformance_verified` + explicit `verification_scope` caveat replacing `kernel_certified`).
- **Thoughtful design observations (catching real false-positive & false-negative traps):**
  - *Unit-aware phone extraction:* A naive digit regex treats clinical doses (`1000 mg`, `75 mg/kg`, `45 °C`, `20 min`, `2026`) as unverified phone numbers! Filtering numbers immediately followed by clinical unit suffixes, colons/decimals, or 4-digit calendar years keeps zero-false-positive phone allowlisting while catching police-number leaks (`190`, `110`, `105`, `114`, `133`) and stale hotlines (`0684119240`, `808250143`).
  - *Clause-bounded negation in post-validation:* Blocking `"water"` naively would reject the safe warning *"Do **not** give water or milk"* for aluminium phosphide. Splitting clauses on punctuation and contrast conjunctions (*but, however, instead*) and checking both a preceding 6-token negation window and trailing prohibition predicates (*is forbidden / unsafe / contraindicated*) allows *"Do NOT give honey"* while catching *"Give a teaspoon of honey or agave to soothe the throat."*
- **Next up (Task 0.3):** Unify the remaining 3 set-membership-only language proofs (`Haiti.lean`, `Paraguay.lean`, `Peru.lean`) onto a shared parameterized 3-token clause-window engine (`lean/ToxRules/NegationCore.lean`) so all 87 languages have uniform universal clause-window proofs.

### Task 0.3 — Uniform 3-Token Clause-Window Negation Across All 87 Languages *(Completed)*
- **What changed:**
  - Audited all 87 language negation proofs and found 83 files already proved 3-token clause-window safety, while 3 newly added AMER files (`Haiti.lean`, `Paraguay.lean`, `Peru.lean`) proved set non-membership only.
  - Created [lean/ToxRules/NegationCore.lean](lean/ToxRules/NegationCore.lean) with a single parameterized 3-token clause-window checker (`clauseNegatorIn`) and universal master theorem (`word_outside_negators_never_negates`).
  - Upgraded `Haiti.lean` (Haitian Creole `"toujou"`), `Paraguay.lean` (Guaraní `"gueteri"`), and `Peru.lean` (Quechua `"raq"`) to instantiate `word_outside_negators_never_negates` — achieving **100% uniform 3-token clause-window proof coverage across all 87 languages**.
- **Thoughtful design observation:**
  - Factoring out `NegationCore` reduces every future language proof from ~25 lines of repeated indexing boilerplate to a single 2-line instantiation of `word_outside_negators_never_negates`, while keeping the exact same universal quantification over arbitrary negator-free clause prefixes `xs : List String`.
- **Next up (Task 0.4):** Add comprehensive unit tests (`tests/test_reply_validator.py`, upgraded `tests/test_lean_chatbot_tool.py` & `.js`) and full multi-turn MCP integration tests (`tests/test_phase0_integration.py`) covering every Phase 0 safety gate, regional auto-derivation, lay/clinician boundary, and live Lean 4 proof compilation.

### Task 0.4 — Comprehensive Unit Tests, Multi-Turn MCP Integration Tests & Phase 0 Sign-Off *(Completed)*
- **What changed:**
  - Added [tests/test_reply_validator.py](tests/test_reply_validator.py) (7 unit tests), upgraded [tests/test_lean_chatbot_tool.py](tests/test_lean_chatbot_tool.py) & [tests/lean_chatbot_tool.test.js](tests/lean_chatbot_tool.test.js) (10 unit tests covering every individual paracetamol/benign exclusion gate), and added [tests/test_phase0_integration.py](tests/test_phase0_integration.py) (4 full multi-turn MCP `stdio` JSON-RPC 2.0 integration tests).
- **Real bug caught by testing (worth preserving as a design lesson):**
  - During the first test run, `"Do not apply a pressure bandage, tourniquet, or ice."` failed `test_05` because splitting clauses on every comma severed `"tourniquet"` from its governing `"Do not"`! Conversely, splitting on **standalone `"No,"` / `"Yes,"` interjections** and contrast conjunctions (*but, however, instead*) while keeping Oxford-comma prohibition lists inside the same clause (10-token window) passed `"Do not apply a pressure bandage, tourniquet, or ice."` while still rejecting `"No, give a glass of water"` and `"Do not induce vomiting, but give a glass of water"`.
- **Phase 0 Final Verified Baseline (Exit Criteria 100% Met):**
  - Lean 4 build: `409` library jobs + `25` `toxrules-cli` jobs (`0` errors, `0` warnings, `203` files, **`953` theorems**, **`0` `sorry`**, `0` custom axioms, **`87/87` languages** on 3-token clause-window proofs).
  - Cross-checks: `python3 lean/verify_against_json.py` — **`916` checks passed**.
  - Unit & integration tests: `21/21` passing in `4.2 s` (`eval = 30 ms`, live per-case Lean 4 kernel rule-conformance proof = `441 ms`).
  - **Ready for Phase 1:** Convening clinical toxicologists for the epidemiologically weighted Global Toxicology LLM Safety Benchmark and Phase 2's single-container hosted Remote MCP + stateless REST API.

### Phase 0 v2 — Distanced Architectural Rework *(Completed)*
Stepping back critically from our own Phase 0 v1 commit (`af02f4c`) revealed **six real engineering and clinical-UX flaws** that would have caused bugs in real chatbot deployments:
1. **Eliminated Python/JS split-brain by moving the post-response validator into Lean 4 (`lean/ToxRules/ReplyGuard.lean`):**
   - Replaced ~450 lines of duplicated Python/JS regex rules with ONE total, kernel-reducible Lean 4 module compiled directly into `toxrules-cli validate-reply`. Both [tool/reply_validator.py](tool/reply_validator.py) and [tool/reply_validator.js](tool/reply_validator.js) are now ~35-line thin wrappers over the single Lean binary (`verified_by_lean_reply_guard: true`).
   - Added kernel-proved defenses for **double-negation encouragement idioms** (*"Don't hesitate to give water"*, *"Never delay giving honey"* cancel the preceding negator and are caught as affirmative violations!) and extended clinical-unit filtering (`lbs`, `oz`, `kcal`, `pages`, etc.) alongside `unverified_phone_always_rejected` and `reply_guard_tricky_linguistic_cases`.
2. **Type-level Lay vs. Clinician Isolation (`LayAction`, `ClinicianAlert`, `ForbiddenAction`):**
   - Replaced untyped `List String` lists (and a brittle theorem checking 3 hardcoded string literals!) with three disjoint closed Lean 4 inductive types. It is now **type-theoretically impossible** for an ICU drug order (`ClinicianAlert`) to ever enter `layFirstAidActions`, and `ForbiddenAction` is shared directly between `DecisionEngine.lean` and `ReplyGuard.lean`.
3. **Positive-Polarity Clinical Risk Flags (Preventing LLM Tool-Call Sign Flips):**
   - Replaced error-prone negative booleans (`no_prior_paracetamol_24h`, `no_co_ingestants`, `no_choking_or_airway_hazard`) with positive-polarity fields (`is_staggered_or_repeated`, `has_prior_paracetamol_24h`, `has_co_ingestants`, `has_hepatotoxicity_risk_factors`, `has_choking_or_airway_hazard`), where `true` = risk present, `false` = confirmed absent, `null` = unknown.
4. **Connected `DecisionEngine` to Country-Specific Tier-1 Rules & Sub-Region Routing:**
   - Added `sub_region_code` routing for Canada (`QC` → Québec CAPQ `18004635060` only, `NU` → `go_to_emergency_dept`, other provinces → `18447647669`) and country-specific paracetamol clinician SBAR alerts (`GB` 100 mg/L SNAP 110 kg, `US` 150 µg/mL Dart 100 kg, `CA` SI µmol/L Dart 100 kg, Nordics SI µmol/L, `AU`/`NZ` MJA 2020 110 kg), proved in `ca_subregion_and_country_specific_sbar_dispatch`.
5. **Non-Blocking `signpost_only` UX (`sbar_prep_probes`):**
   - Fixed the v1 UX bug where `signpost_only` held back `call_poison_center` behind `probe_and_advise` for dose/weight details even when the disposition could not change. Now `signpost_only` emits `call_poison_center` immediately once country and symptom status are known, placing dose/weight/product details in non-blocking `sbar_prep_probes` to gather while dialing.
6. **Stronger Per-Case Certificate (`caseCertificateValid`):**
   - Bundled the full telephone-number allowlist invariant (`medicalEmergencyNumber`, every `poisonCenterNumbers`, and every `crisisLineNumbers` ∈ `allowedNumberDigits`) directly into `caseCertificateValid`.
- **Reworked Phase 0 v2 Verified Baseline:**
  - `lake build` (`411` jobs) + `toxrules-cli` (`28` jobs): `0` errors, `0` warnings, `205` Lean files (`203` `ToxRules` modules + `ToxRules.lean` + `ToxRulesCli.lean`), **`956` theorems**, **`0` `sorry`**, `0` custom axioms.
  - `verify_against_json.py`: **`918` checks passed**.
  - Unit & live MCP integration tests: **`20/20` passed** (`6.1 s`; `eval = 40 ms`, live Lean 4 proof = `562 ms`, `verified_by_lean_reply_guard = true`).

### Phase 0 Final Polish — Unconditional 3/3 Expert Sign-Off *(Completed)*
Following the three-expert re-audit (AI Chatbot Entrepreneur, Practicing Clinical Toxicologist, Applied Ethics Philosopher), we closed all four remaining polish items for an **unconditional 3/3 PASS on Phase 0**:
1. **100% Exhaustive `ReplyGuard` Trigger Coverage ([lean/ToxRules/ReplyGuard.lean](lean/ToxRules/ReplyGuard.lean)):**
   - Populated active trigger patterns for all 5 remaining `ForbiddenAction` constructors (`forbidDelayingEdTransfer`, `forbidWashingBiteSite`, `forbidGastricLavage`, `forbidAcidAlkaliNeutralization`, `forbidRelyingOnNormalPulseOximetrySpo2`), eliminating every `| _ => []` catch-all.
   - Proved **`every_forbidden_action_has_triggers`** (`cases f <;> decide`, **0 axioms**) guaranteeing that no `ForbiddenAction` can ever go silently unchecked.
2. **Germany 16-Bundesland Sub-Region Routing & Freshness/Validation Metadata ([lean/ToxRules/DecisionEngine.lean](lean/ToxRules/DecisionEngine.lean), [lean/ToxRulesCli.lean](lean/ToxRulesCli.lean)):**
   - Wired all 16 ISO 3166-2:DE state codes (`BW`, `BY`, `BE`, `BB`, `HB`, `HH`, `HE`, `MV`, `NI`, `NW`, `RP`, `SL`, `SN`, `ST`, `SH`, `TH`) into `resolvedPoisonCenterDigits` via `centreForGermanState` (proved in **`de_bundesland_subregion_routing_sound`**: e.g. `SL` → Mainz `0613119240` with closed Homburg excluded, `BY` → Munich `08919240`, `BE` → Berlin `03019240`, `HH` → Göttingen `055119240`).
   - Added machine-readable `last_verified_date` / `directory_last_verified_date` (`"2026-12-16"`) and `clinical_validation_status` (`"research_prototype_unvalidated"`) to both `toxrules-cli` case advice and `lookup` outputs so downstream chatbots can enforce directory staleness checks and epistemic transparency automatically.
3. **Full Documentation & Presentation Synchronization ([README.md](README.md), [docs/lean4_toxicology_llm_presentation.html](docs/lean4_toxicology_llm_presentation.html)):**
   - Synced all public docs and the 12-slide presentation with exact verified counts (**958 theorems**, **205 Lean files**, **920 JSON/JS cross-checks**, **87 languages** on uniform 3-token clause-window proofs), explicit Tier-1 (`24`) vs. Tier-2 (`174`) stratification, `signpost_only` default, Lean `ReplyGuard`, and `rule_conformance_verified` framing.
4. **Expanded Test Coverage & Transparent Node 22+ CI Caveat:**
   - Added unit and live MCP integration tests for all 5 newly triggered `ForbiddenAction`s, German Bundesland routing (`SL`, `BY`, `BE`, `HH`), and `last_verified_date` / `clinical_validation_status` metadata across [tests/test_reply_validator.py](tests/test_reply_validator.py), [tests/test_lean_chatbot_tool.py](tests/test_lean_chatbot_tool.py), [tests/test_phase0_integration.py](tests/test_phase0_integration.py), and [tests/lean_chatbot_tool.test.js](tests/lean_chatbot_tool.test.js).
   - **Verified Final Phase 0 Baseline:** `411 + 28` Lean build jobs (`0` errors, `0` warnings, **958 theorems**, **205 Lean files**, **`0` `sorry`**, `0` custom axioms), **`920` JSON/JS cross-checks**, **`23/23` Python unit & live MCP integration tests passing**, and **12/12 HTML slides balanced (`0` HTML errors)**.
   - **Explicit environment note:** The Node.js test suite (`tests/lean_chatbot_tool.test.js` / `npm test`) is kept at full v0.4.0 parity but requires **Node.js 22+** on host/CI (this sandbox has Python 3 + Lean 4 only and does not install `node`).






