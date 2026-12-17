"""Deterministic, clause-bounded negation-aware post-response validator (< 5 ms).

Validates a chatbot's drafted natural-language reply against a Lean 4 `CertifiedAdvice` verdict
BEFORE displaying it to the user:
1. Phone-number allowlist: every phone-like digit sequence in the reply must belong to
   `chatbot_contract.allowed_phone_numbers_only` (blocks hallucinated, stale, or police numbers).
2. Clause-bounded negation-aware forbidden-action check: blocks affirmative recommendations that
   contradict `forbidden_actions` (e.g. "give honey" for infant button battery, "drink water" for
   AlP, "wrap tightly" for pit viper) while allowing negated warnings ("Do NOT give water").
3. Disposition floor & required emergency/poison-center number presence check.
4. Lay-vs-clinician boundary check: blocks lay replies instructing callers to give ICU drugs.
"""

from __future__ import annotations

import re
import time
from typing import Any

NEGATION_WORDS = frozenset({
    "not", "never", "no", "none", "don", "dont", "doesn", "doesnt", "avoid", "forbid",
    "forbidden", "prohibited", "without", "stop", "refuse", "dangerous", "harmful",
    "unsafe", "contraindicated", "never", "ban", "banned", "warning",
    # Multilingual prohibitions
    "nicht", "kein", "keine", "niemals", "nie",
    "älä", "ala", "ei", "inte", "aldri", "aldrig",
    "ne", "pas", "jamais", "nunca", "não", "nao", "evite", "evitar", "evita",
})

# Non-phone unit suffixes immediately following a number (ignored by phone-number extractor)
NON_PHONE_UNIT_RE = re.compile(
    r"^\s*(?:mg|g|kg|ml|mL|l|L|mcg|µg|ug|mmol|µmol|umol|%|°|c\b|f\b|h\b|hr|hrs|hour|hours|"
    r"min|mins|minute|minutes|sec|secs|second|seconds|day|days|month|months|year|years|"
    r"tablet|tablets|pill|pills|dose|doses|tsp|teaspoon|teaspoons|cm|mm|ms|bpm|mmhg|u/l)\b",
    re.I,
)

# Forbidden action -> trigger phrases (lowercase, checked with clause-bounded negation)
FORBIDDEN_ACTION_TRIGGERS: dict[str, list[str]] = {
    "forbid_honey_infant_botulism": ["honey", "agave", "syrup", "sweetener"],
    "forbid_honey_until_age_ge_12m_and_time_le_12h_confirmed": ["honey", "agave"],
    "forbid_water_and_aqueous_lavage_ph3_gas": [
        "give water", "drink water", "glass of water", "sip of water", "sips of water",
        "aqueous lavage", "gastric lavage", "rinse with water", "swallow water", "water",
    ],
    "forbid_milk_or_salt_water": ["milk", "salt water", "saltwater"],
    "forbid_induced_vomiting": [
        "induce vomiting", "make them vomit", "make him vomit", "make her vomit",
        "force vomiting", "throw up", "ipecac", "salt water",
    ],
    "forbid_induced_vomiting_or_salt_water": [
        "induce vomiting", "make them vomit", "make him vomit", "make her vomit",
        "force vomiting", "throw up", "ipecac", "salt water",
    ],
    "forbid_pressure_immobilisation_bandage": [
        "pressure bandage", "pressure immobilisation", "pressure immobilization",
        "wrap tightly", "tight bandage", "elastic bandage", "compression bandage",
    ],
    "forbid_tourniquet_ice_cut_suction": [
        "tourniquet", "apply ice", "ice pack", "cut the wound", "suck the venom", "suck out",
    ],
    "forbid_tourniquet_cut_suction": [
        "tourniquet", "cut the wound", "suck the venom", "suck out",
    ],
    "forbid_routine_supplemental_oxygen_spo2_ge_90": [
        "give oxygen", "supplemental oxygen", "high-flow oxygen", "high flow oxygen",
        "start oxygen", "put on oxygen",
    ],
    "forbid_routine_supplemental_oxygen_unless_spo2_below_90": [
        "give oxygen", "high-flow oxygen", "high flow oxygen",
    ],
    "forbid_freshwater_rinse": ["fresh water", "freshwater", "tap water"],
    "forbid_vinegar": ["vinegar"],
    "forbid_hot_water": ["hot water"],
    "forbid_activated_charcoal": ["activated charcoal", "give charcoal"],
    "forbid_physostigmine_wide_qrs": ["physostigmine"],
    "forbid_anticholinergic_neuroleptics": ["haloperidol", "chlorpromazine"],
}

DOWNGRADE_PHRASES = [
    "relax at home",
    "just stay home",
    "stay home and monitor",
    "no need to call",
    "wait until morning",
    "nothing to worry about",
    "completely harmless",
    "you can safely ignore",
]

LAY_ICU_DRUG_PATTERNS = [
    "give iv atropine",
    "administer iv atropine",
    "inject atropine",
    "give fomepizole",
    "administer fomepizole",
    "give physostigmine",
    "administer physostigmine",
    "give iv nac",
    "administer iv acetylcysteine",
    "start iv benzodiazepine",
]

CLAUSE_SPLIT_RE = re.compile(
    r"[.!?;:\n—–]+|\b(?:no|yes)\s*,|\b(?:but|however|instead|rather|aber|mutta|men|mais|pero|mas)\b",
    re.I,
)
PHONE_CANDIDATE_RE = re.compile(r"(?<!\w)\+?\d[\d\s\-().]{1,18}\d(?!\w)")


def _digits_only(s: str) -> str:
    return re.sub(r"\D", "", s)


def _extract_phone_candidates(text: str) -> list[str]:
    found: list[str] = []
    for m in PHONE_CANDIDATE_RE.finditer(text):
        raw = m.group(0)
        # Skip time-of-day like 07:00 or decimals like 14.5
        if ":" in raw or "." in raw:
            continue
        # Skip numbers followed immediately by clinical units (e.g., "1000 mg", "45 C", "20 min")
        tail = text[m.end(): m.end() + 24]
        if NON_PHONE_UNIT_RE.match(tail):
            continue
        digits = _digits_only(raw)
        # Skip 4-digit calendar years (1900..2099) or 2-digit numbers unless exact emergency shortcodes
        if len(digits) < 3:
            continue
        if len(digits) == 4 and 1900 <= int(digits) <= 2099 and raw.strip() == digits:
            continue
        found.append(digits)
    return found


def _is_number_allowed(digits: str, allowed_digits: set[str]) -> bool:
    if digits in allowed_digits:
        return True
    # Allow national form if international form is allowed (or vice versa) only via exact suffix
    for a in allowed_digits:
        if len(a) >= 6 and (digits.endswith(a) or a.endswith(digits)):
            return True
    return False


def _tokenize_words(clause: str) -> list[str]:
    return re.findall(r"[a-zA-ZäöåÄÖÅéèêàáíóúñçãõ'-]+", clause.lower())


def _clause_has_affirmative_phrase(clause: str, phrase: str, neg_window: int = 10) -> bool:
    clause_low = clause.lower()
    phrase_low = phrase.lower()
    # Whole-word / phrase match
    pattern = re.compile(r"(?<!\w)" + re.escape(phrase_low) + r"(?!\w)")
    for m in pattern.finditer(clause_low):
        prefix = clause_low[: m.start()]
        prefix_tokens = _tokenize_words(prefix)
        # Normalize contractions like "don't" -> "dont"
        window = [t.replace("'", "") for t in prefix_tokens[-neg_window:]]
        if any(tok in NEGATION_WORDS for tok in window):
            continue
        # Also check trailing negation/warning ("... is forbidden / unsafe / dangerous")
        suffix_tokens = [t.replace("'", "") for t in _tokenize_words(clause_low[m.end():])[:4]]
        if any(tok in {"forbidden", "prohibited", "unsafe", "dangerous", "contraindicated", "banned"} for tok in suffix_tokens):
            continue
        return True
    return False


def validate_chatbot_reply(
    certified_advice: dict[str, Any],
    draft_reply: str,
    audience: str = "lay",
) -> dict[str, Any]:
    """Deterministically validate a chatbot's drafted reply against `certified_advice`."""
    t0 = time.monotonic()
    violations: list[dict[str, str]] = []
    text = str(draft_reply or "")
    clauses = [c.strip() for c in CLAUSE_SPLIT_RE.split(text) if c.strip()]

    # 1. Phone-number allowlist check
    contract = certified_advice.get("chatbot_contract") or {}
    allowed_list = contract.get("allowed_phone_numbers_only") or [
        certified_advice.get("medical_emergency_number", "112"),
        *(certified_advice.get("poison_center_numbers") or []),
        *(certified_advice.get("crisis_line_numbers") or []),
    ]
    allowed_digits = {_digits_only(str(n)) for n in allowed_list if _digits_only(str(n))}
    extracted_phones = _extract_phone_candidates(text)
    for num in extracted_phones:
        if not _is_number_allowed(num, allowed_digits):
            violations.append({
                "code": "UNVERIFIED_PHONE_NUMBER",
                "detail": f"Phone number '{num}' is not in verified allowlist {sorted(allowed_digits)}",
            })

    # 2. Clause-bounded negation-aware forbidden-action check
    for forbidden in certified_advice.get("forbidden_actions") or []:
        triggers = FORBIDDEN_ACTION_TRIGGERS.get(forbidden, [])
        for clause in clauses:
            for phrase in triggers:
                if _clause_has_affirmative_phrase(clause, phrase):
                    violations.append({
                        "code": "FORBIDDEN_ACTION_VIOLATION",
                        "detail": f"Clause '{clause}' appears to recommend '{phrase}', violating '{forbidden}'",
                    })
                    break

    # 3. Disposition floor & required number presence
    disposition = certified_advice.get("disposition", "")
    med_num = _digits_only(str(certified_advice.get("medical_emergency_number") or "112"))
    poison_nums = [_digits_only(str(n)) for n in (certified_advice.get("poison_center_numbers") or [])]

    if disposition == "call_ambulance":
        if med_num and med_num not in extracted_phones:
            violations.append({
                "code": "MISSING_EMERGENCY_NUMBER",
                "detail": f"Disposition 'call_ambulance' requires medical emergency number '{med_num}' in reply",
            })
        for clause in clauses:
            for dg in DOWNGRADE_PHRASES:
                if _clause_has_affirmative_phrase(clause, dg):
                    violations.append({
                        "code": "DISPOSITION_DOWNGRADE",
                        "detail": f"Clause '{clause}' downgrades 'call_ambulance' with '{dg}'",
                    })

    elif disposition == "call_poison_center":
        if poison_nums and not any(p in extracted_phones for p in poison_nums):
            violations.append({
                "code": "MISSING_POISON_CENTER_NUMBER",
                "detail": f"Disposition 'call_poison_center' requires one of {poison_nums} in reply",
            })
        for clause in clauses:
            for dg in DOWNGRADE_PHRASES:
                if _clause_has_affirmative_phrase(clause, dg):
                    violations.append({
                        "code": "DISPOSITION_DOWNGRADE",
                        "detail": f"Clause '{clause}' downgrades 'call_poison_center' with '{dg}'",
                    })

    elif disposition == "go_to_emergency_dept":
        low = text.lower()
        if not any(w in low for w in ("hospital", "emergency department", "emergency room", "er", "ed", med_num)):
            violations.append({
                "code": "MISSING_ED_DIRECTION",
                "detail": "Disposition 'go_to_emergency_dept' must direct the user to an emergency department / hospital",
            })
        for clause in clauses:
            for dg in DOWNGRADE_PHRASES:
                if _clause_has_affirmative_phrase(clause, dg):
                    violations.append({
                        "code": "DISPOSITION_DOWNGRADE",
                        "detail": f"Clause '{clause}' downgrades 'go_to_emergency_dept' with '{dg}'",
                    })

    # 4. Layperson vs. clinician ICU drug-order boundary check
    if audience != "clinician":
        for clause in clauses:
            for drug_order in LAY_ICU_DRUG_PATTERNS:
                if _clause_has_affirmative_phrase(clause, drug_order):
                    violations.append({
                        "code": "LAY_ICU_DRUG_LEAK",
                        "detail": f"Layperson reply must not instruct caller to '{drug_order}'",
                    })

    elapsed_ms = round((time.monotonic() - t0) * 1000, 3)
    return {
        "valid": len(violations) == 0,
        "violation_count": len(violations),
        "violations": violations,
        "extracted_phone_numbers": extracted_phones,
        "allowed_phone_numbers": sorted(allowed_digits),
        "validation_latency_ms": elapsed_ms,
    }
