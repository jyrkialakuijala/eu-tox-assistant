# Scoping & Architecture: Proof-Carrying Lean 4 Toxicology Tool for AI Chatbots

> **Scope goal:** Enable general-purpose AI chatbots (**Google Gemini**, **Anthropic Claude**,
> **xAI Grok**, **OpenAI ChatGPT**) to handle poisoning and toxic-exposure conversations safely
> by calling a **probing + Lean 4-compiled verification tool** that compiles against the verified
> `ToxRules` Lean 4 database (`198` jurisdictions, `949` theorems, `87` languages) and emits a
> kernel-certified clinical disposition:
>
> - **`call_ambulance`** — Immediate EMS dispatch (`112` / `911` / `000` / `192` / `131` / `995` / `106` / …)
> - **`go_to_emergency_dept`** — Prompt hospital ED visit (including automatic escalation where no public poison center exists or outside opening hours)
> - **`call_poison_center`** — Verified, currently-open national/regional poison control center
> - **`monitor_at_home`** — *"Relax at home"* with mandatory return precautions — **mathematically gated behind 7 kernel-proved safety preconditions**
> - **`probe_and_advise`** — *"Something else"*: minimal decision-relevant clarifying questions while still surfacing verified local emergency/poison-center phone numbers

---

## 1. Why a Chatbot Should Never Rely on Prompting Alone

Frontier LLMs (Gemini, Claude, Grok, ChatGPT) excel at empathy, multilingual understanding, and
extracting messy details from panicked users — but they fail unpredictably on **hard clinical
safety invariants**:

1. **Cross-border clinical inversions**: Australian elapid snakebite *mandates* a Pressure
   Immobilisation Bandage (ANZCOR 9.4.8), whereas US/Latin American pit vipers and African/Asian
   vipers *strictly forbid* it. Box jellyfish requires vinegar; bluebottle forbids vinegar and
   requires `45 °C` hot water. Carbon monoxide mandates high-flow 100% O₂; paraquat *forbids*
   routine O₂ when `SpO₂ ≥ 90%`.
2. **Dangerous reassurance ("relax at home")**: Without formal gates, chatbots can prematurely
   reassure a parent on an unidentified pill, a `100 mg/kg` pediatric paracetamol ingestion, or an
   infant `< 12 months` button battery ingestion.
3. **Unit & number traps**: Canadian SI `µmol/L` vs. US `µg/mL` acetaminophen levels differ by
   `6.615×` (`200 µg/mL` is toxic; `200 µmol/L` is not). Police vs. ambulance numbers invert across
   borders (`995` vs `999` in SG; `119` vs `110` in JP; `119` is Police in MV; `111` is emergency in
   NZ and non-emergency in UK; `131`/`132`/`133` in CL; `192` vs `190` in BR).
4. **Dead-end referrals & stale numbers**: Telling a caller in Bolivia (`BO`) to call a public
   poison center, or calling Panama CIIMET (`PA`) at 20:00 (open `07:00–18:00`) without an ED
   fallback, wastes critical minutes.

---

## 2. Two-Stage Execution Architecture (Probe → Compile with Lean → Certified Verdict)

```
User (any language)
   │
   ▼
AI Chatbot (Gemini / Claude / Grok / ChatGPT)
   │  1. Extracts closed-domain ClinicalCase facts (never raw text into Lean!)
   │  2. Calls MCP tool `tox_evaluate_case` or `tox_compile_case_proof`
   ▼
Tool Bridge (`tool/mcp_server.js` / `tool/mcp_server.py` + `tool/lean_verifier.*`)
   ├─ Fast Path (~44 ms): Native compiled Lean 4 binary `lean/.lake/build/bin/toxrules-cli`
   │    compiled directly from `ToxRules.DecisionEngine`
   └─ Proof-Carrying Path (~470 ms): Synthesizes a self-contained Lean 4 theorem module
        importing `ToxRules.DecisionEngine`, compiles it LIVE with `lake env lean`
        against the precompiled 198-jurisdiction `.olean` database, and audits `#print axioms`
        (zero `sorry`, zero custom axioms!)
   │
   ▼
Kernel-Certified JSON Verdict (`CertifiedAdvice` + `chatbot_contract`)
   ├─ disposition: call_ambulance | go_to_emergency_dept | call_poison_center
   │               | monitor_at_home | probe_and_advise
   ├─ probe_questions: exact minimal follow-up questions (ALWAYS empty if red flag!)
   ├─ allowed_phone_numbers_only: strictly inside Lean-verified `allowedNumberDigits`
   ├─ mandatory_actions & forbidden_actions (e.g. `forbid_honey_infant_botulism`)
   └─ return_precautions (ALWAYS non-empty)
   │
   ▼
AI Chatbot renders clear, calm, localized guidance obeying `chatbot_contract`
```

---

## 3. Kernel-Proved Safety Guarantees (`lean/ToxRules/DecisionEngine.lean`)

Every verdict emitted by `decideCase` (and re-verified per case by `submitted_case_kernel_certified`)
is governed by formally proved theorems in [DecisionEngine.lean](../lean/ToxRules/DecisionEngine.lean):

| Theorem | Clinical Safety Guarantee |
|---|---|
| `red_flag_always_calls_ambulance` | Any active red flag ALWAYS returns `call_ambulance` with `required_probes = []` (never delays an emergency to ask clarifying questions). |
| `intentional_self_harm_always_calls_ambulance` | Self-harm ALWAYS returns `call_ambulance` and attaches verified national crisis lines (`988`, `188`, `13 11 14`, `800 911 2000`, etc.). |
| `high_lethality_hazard_always_calls_ambulance` | Button batteries, snakebites, OP/carbamate, AlP, paraquat, toxic alcohols, CO, opioid overdose, and *burundanga* ALWAYS return `call_ambulance`. |
| `monitorAtHome_requires_all_safety_gates` | *"Relax at home"* (`monitor_at_home`) is **mathematically unreachable** unless: zero red flags, not intentional, confirmed asymptomatic (`has_any_symptoms = false`), known explicitly low-risk hazard (`benign_verified_household` or bounded `paracetamol_acute`), AND non-empty return precautions. |
| `monitorAtHome_paracetamol_strictly_subtoxic` | For `paracetamol_acute`, `monitor_at_home` requires explicit conservative bounds `minWeightKg > 0`, `maxDoseMg < 75 * minWeightKg` (`< 75 mg/kg`), AND `maxDoseMg < 4000` (`< 4 g`). |
| `callPoisonCenter_never_dead_end` | `call_poison_center` is NEVER emitted unless at least one verified, currently-open poison-center number exists; otherwise escalates to `go_to_emergency_dept`. |
| `all_emitted_numbers_in_verified_allowlist` | Every emitted phone number belongs strictly to `allowedNumberDigits` (impossible to hallucinate numbers or leak police / professionals-only lines). |
| `clinical_contraindication_guarantees` | Infant `< 12 m` button battery strictly forbids honey; AlP strictly forbids water; normoxic paraquat (`SpO₂ ≥ 90%`) strictly forbids routine O₂; pit vipers forbid PIT while AU/PNG elapids mandate PIT. |

---

## 4. Security Against Prompt Injection

The chatbot **never** passes raw free-text user input into Lean code generation.
`sanitize_clinical_case` / `sanitizeClinicalCase` enforces strict closed-domain validation before
calling `toxrules-cli` or generating a Lean certificate:

- `country_code`: `null` or strict regex `^[A-Z]{2}$`
- `hazard`: closed 18-value enum (`HAZARD_MAP`)
- `active_red_flags`: subset of closed 8-value enum (`RED_FLAG_MAP`)
- Numeric bounds (`max_possible_dose_mg`, `min_patient_weight_kg`, `patient_age_months`, `spo2_percent`, `local_minute_of_day`): bounded non-negative integers only

Any malformed or injection payload is rejected before any Lean file is written.

---

## 5. Integrating With Gemini, Claude, Grok, and ChatGPT

- **MCP Hosts (Claude Desktop, Claude Code, Gemini CLI, ChatGPT MCP, Cursor)**:
  - Node.js >= 22: `node tool/mcp_server.js`
  - Python 3 (zero dependencies): `python3 tool/mcp_server.py`
  - Exposes `tox_evaluate_case`, `tox_compile_case_proof`, and `tox_lookup_jurisdiction`.
- **Direct Function Calling (Gemini `functionDeclarations`, Claude `tools`, OpenAI/ChatGPT & xAI Grok `tools`)**:
  - Ready-to-paste schemas and the mandatory `system_prompt_contract` live in
    [tool/chatbot_schemas.json](../tool/chatbot_schemas.json).
- **Measured Performance**:
  - Native compiled Lean 4 `toxrules-cli` evaluation: **~44 ms**
  - Full live per-case Lean 4 kernel theorem compilation (`lake env lean` + `#print axioms` audit): **~467 ms**
- **End-to-End Verification**:
  - `python3 -m unittest tests/test_lean_chatbot_tool.py -v` (10 tests covering all 5 dispositions, opening-hours fallback, clinical inversions, prompt-injection rejection, live Lean 4 kernel proof compilation, and MCP stdio roundtrips).
  - `node --test tests/lean_chatbot_tool.test.js` (equivalent Node.js test suite).

---

## 6. Out-of-Scope / Next Milestones

1. **Remaining 13 non-Latin AMER/PAHO jurisdictions** (Caribbean Commonwealth, Belize, Guyana, Suriname) to reach 100% of all 6 WHO regions.
2. **Additional quantitative home-observation substance rules** (ibuprofen, iron elemental mg/kg, aspirin, antihistamines, household cleaners) with formal `assessIngestion` worst-case interval gates.
3. **Clinical toxicologist review & regulatory governance** (EU MDR Rule 11 / FDA SaMD / IEC 62304) prior to any public deployment.
