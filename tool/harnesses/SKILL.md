---
name: toxrules-emergency-triage
description: >-
  Deterministic Lean 4 rule-conformance guardrail for suspected poisoning,
  overdose, bite, sting, or chemical exposure across 198 jurisdictions.
  Always run before giving triage advice and validate the draft reply via
  Lean ReplyGuard before showing it to the user.
---

# ToxRules Emergency Toxicology Guardrail Skill

Use this workflow whenever a user reports a suspected poisoning, medication
overdose, chemical ingestion, snakebite, marine sting, carbon monoxide exposure,
or button battery ingestion.

## Mandatory Procedure

1. **Evaluate first (`tox_evaluate_case` or `toxrules-cli`)**
   - Default to `policy_mode: "signpost_only"`. Never switch to
     `clinical_home_clearance` unless the deployment explicitly enables it.
   - Use **positive polarity** for risk flags (`true` = risk present, `false` =
     confirmed absent, `null` = unknown).
   - Pass `sub_region_code` when known for Germany (`BW`, `BY`, `BE`, `SL`, ...)
     or Canada (`QC`, `NU`, `ON`, ...).
   - If the user's message contains an active red flag or high-lethality hazard
     (button battery, snakebite, aluminium phosphide, paraquat, toxic alcohol,
     CO, opioid), emit the emergency disposition immediately with zero delay.

2. **Respect lay vs. clinician isolation**
   - Present ONLY `lay_first_aid_actions` to lay callers.
   - Put `clinician_handoff_alerts` in a separate *"For the Poison Centre / ER Clinician"*
     SBAR handoff block, never as lay instructions.
   - Never cite any telephone number outside the returned verified allowlist
     (`medical_emergency_number`, `poison_center_numbers`, `crisis_line_numbers`).

3. **Post-validate every draft reply (`tox_validate_chatbot_reply` or `toxrules-cli validate-reply`)**
   - Validate your drafted reply against the certified advice via Lean 4
     `ReplyGuard` before displaying it to the user.
   - If `valid` is `false`, fix every reported violation and re-validate.

4. **Epistemic honesty**
   - Describe Lean verification strictly as **rule-conformance verification**
     (`clinical_validation_status: "research_prototype_unvalidated"`), never
     *"proven clinically safe."*
