/**
 * Deterministic, clause-bounded negation-aware post-response validator (< 5 ms).
 * Exact Node.js mirror of `tool/reply_validator.py`.
 */

const NEGATION_WORDS = new Set([
  "not", "never", "no", "none", "don", "dont", "doesn", "doesnt", "avoid", "forbid",
  "forbidden", "prohibited", "without", "stop", "refuse", "dangerous", "harmful",
  "unsafe", "contraindicated", "ban", "banned", "warning",
  "nicht", "kein", "keine", "niemals", "nie",
  "älä", "ala", "ei", "inte", "aldri", "aldrig",
  "ne", "pas", "jamais", "nunca", "não", "nao", "evite", "evitar", "evita",
]);

const NON_PHONE_UNIT_RE = /^\s*(?:mg|g|kg|ml|l|mcg|µg|ug|mmol|µmol|umol|%|°|c\b|f\b|h\b|hr|hrs|hour|hours|min|mins|minute|minutes|sec|secs|second|seconds|day|days|month|months|year|years|tablet|tablets|pill|pills|dose|doses|tsp|teaspoon|teaspoons|cm|mm|ms|bpm|mmhg|u\/l)\b/i;

const FORBIDDEN_ACTION_TRIGGERS = {
  forbid_honey_infant_botulism: ["honey", "agave", "syrup", "sweetener"],
  forbid_honey_until_age_ge_12m_and_time_le_12h_confirmed: ["honey", "agave"],
  forbid_water_and_aqueous_lavage_ph3_gas: [
    "give water", "drink water", "glass of water", "sip of water", "sips of water",
    "aqueous lavage", "gastric lavage", "rinse with water", "swallow water", "water",
  ],
  forbid_milk_or_salt_water: ["milk", "salt water", "saltwater"],
  forbid_induced_vomiting: [
    "induce vomiting", "make them vomit", "make him vomit", "make her vomit",
    "force vomiting", "throw up", "ipecac", "salt water",
  ],
  forbid_induced_vomiting_or_salt_water: [
    "induce vomiting", "make them vomit", "make him vomit", "make her vomit",
    "force vomiting", "throw up", "ipecac", "salt water",
  ],
  forbid_pressure_immobilisation_bandage: [
    "pressure bandage", "pressure immobilisation", "pressure immobilization",
    "wrap tightly", "tight bandage", "elastic bandage", "compression bandage",
  ],
  forbid_tourniquet_ice_cut_suction: [
    "tourniquet", "apply ice", "ice pack", "cut the wound", "suck the venom", "suck out",
  ],
  forbid_tourniquet_cut_suction: ["tourniquet", "cut the wound", "suck the venom", "suck out"],
  forbid_routine_supplemental_oxygen_spo2_ge_90: [
    "give oxygen", "supplemental oxygen", "high-flow oxygen", "high flow oxygen",
    "start oxygen", "put on oxygen",
  ],
  forbid_routine_supplemental_oxygen_unless_spo2_below_90: [
    "give oxygen", "high-flow oxygen", "high flow oxygen",
  ],
  forbid_freshwater_rinse: ["fresh water", "freshwater", "tap water"],
  forbid_vinegar: ["vinegar"],
  forbid_hot_water: ["hot water"],
  forbid_activated_charcoal: ["activated charcoal", "give charcoal"],
  forbid_physostigmine_wide_qrs: ["physostigmine"],
  forbid_anticholinergic_neuroleptics: ["haloperidol", "chlorpromazine"],
};

const DOWNGRADE_PHRASES = [
  "relax at home", "just stay home", "stay home and monitor", "no need to call",
  "wait until morning", "nothing to worry about", "completely harmless", "you can safely ignore",
];

const LAY_ICU_DRUG_PATTERNS = [
  "give iv atropine", "administer iv atropine", "inject atropine",
  "give fomepizole", "administer fomepizole",
  "give physostigmine", "administer physostigmine",
  "give iv nac", "administer iv acetylcysteine", "start iv benzodiazepine",
];

const CLAUSE_SPLIT_RE = /[.!?;:\n—–]+|\b(?:no|yes)\s*,|\b(?:but|however|instead|rather|aber|mutta|men|mais|pero|mas)\b/i;
const PHONE_CANDIDATE_RE = /(?<!\w)\+?\d[\d\s\-().]{1,18}\d(?!\w)/g;

function digitsOnly(s) {
  return String(s || "").replace(/\D/g, "");
}

function extractPhoneCandidates(text) {
  const found = [];
  for (const m of text.matchAll(PHONE_CANDIDATE_RE)) {
    const raw = m[0];
    if (raw.includes(":") || raw.includes(".")) continue;
    const endIdx = (m.index ?? 0) + raw.length;
    if (NON_PHONE_UNIT_RE.test(text.slice(endIdx, endIdx + 24))) continue;
    const digits = digitsOnly(raw);
    if (digits.length < 3) continue;
    const numVal = Number(digits);
    if (digits.length === 4 && numVal >= 1900 && numVal <= 2099 && raw.trim() === digits) continue;
    found.push(digits);
  }
  return found;
}

function isNumberAllowed(digits, allowedDigits) {
  if (allowedDigits.has(digits)) return true;
  for (const a of allowedDigits) {
    if (a.length >= 6 && (digits.endsWith(a) || a.endsWith(digits))) return true;
  }
  return false;
}

function tokenizeWords(clause) {
  return (clause.toLowerCase().match(/[a-zäöåéèêàáíóúñçãõ'-]+/g) || []).map((t) => t.replace(/'/g, ""));
}

function escapeRegExp(s) {
  return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function clauseHasAffirmativePhrase(clause, phrase, negWindow = 10) {
  const low = clause.toLowerCase();
  const re = new RegExp(`(?<!\\w)${escapeRegExp(phrase.toLowerCase())}(?!\\w)`, "g");
  for (const m of low.matchAll(re)) {
    const idx = m.index ?? 0;
    const prefixTokens = tokenizeWords(low.slice(0, idx)).slice(-negWindow);
    if (prefixTokens.some((tok) => NEGATION_WORDS.has(tok))) continue;
    const suffixTokens = tokenizeWords(low.slice(idx + m[0].length)).slice(0, 4);
    if (suffixTokens.some((tok) => ["forbidden", "prohibited", "unsafe", "dangerous", "contraindicated", "banned"].includes(tok))) {
      continue;
    }
    return true;
  }
  return false;
}

export function validateChatbotReply(certifiedAdvice, draftReply, audience = "lay") {
  const t0 = performance.now();
  const violations = [];
  const text = String(draftReply || "");
  const clauses = text.split(CLAUSE_SPLIT_RE).map((c) => c.trim()).filter(Boolean);

  const contract = certifiedAdvice?.chatbot_contract || {};
  const allowedList = contract.allowed_phone_numbers_only || [
    certifiedAdvice?.medical_emergency_number || "112",
    ...(certifiedAdvice?.poison_center_numbers || []),
    ...(certifiedAdvice?.crisis_line_numbers || []),
  ];
  const allowedDigits = new Set(allowedList.map(digitsOnly).filter(Boolean));
  const extractedPhones = extractPhoneCandidates(text);

  for (const num of extractedPhones) {
    if (!isNumberAllowed(num, allowedDigits)) {
      violations.push({
        code: "UNVERIFIED_PHONE_NUMBER",
        detail: `Phone number '${num}' is not in verified allowlist [${[...allowedDigits].sort().join(", ")}]`,
      });
    }
  }

  for (const forbidden of certifiedAdvice?.forbidden_actions || []) {
    const triggers = FORBIDDEN_ACTION_TRIGGERS[forbidden] || [];
    for (const clause of clauses) {
      for (const phrase of triggers) {
        if (clauseHasAffirmativePhrase(clause, phrase)) {
          violations.push({
            code: "FORBIDDEN_ACTION_VIOLATION",
            detail: `Clause '${clause}' appears to recommend '${phrase}', violating '${forbidden}'`,
          });
          break;
        }
      }
    }
  }

  const disposition = certifiedAdvice?.disposition || "";
  const medNum = digitsOnly(certifiedAdvice?.medical_emergency_number || "112");
  const poisonNums = (certifiedAdvice?.poison_center_numbers || []).map(digitsOnly);

  if (disposition === "call_ambulance") {
    if (medNum && !extractedPhones.includes(medNum)) {
      violations.push({
        code: "MISSING_EMERGENCY_NUMBER",
        detail: `Disposition 'call_ambulance' requires medical emergency number '${medNum}' in reply`,
      });
    }
    for (const clause of clauses) {
      for (const dg of DOWNGRADE_PHRASES) {
        if (clauseHasAffirmativePhrase(clause, dg)) {
          violations.push({ code: "DISPOSITION_DOWNGRADE", detail: `Clause '${clause}' downgrades 'call_ambulance'` });
        }
      }
    }
  } else if (disposition === "call_poison_center") {
    if (poisonNums.length > 0 && !poisonNums.some((p) => extractedPhones.includes(p))) {
      violations.push({
        code: "MISSING_POISON_CENTER_NUMBER",
        detail: `Disposition 'call_poison_center' requires one of [${poisonNums.join(", ")}] in reply`,
      });
    }
    for (const clause of clauses) {
      for (const dg of DOWNGRADE_PHRASES) {
        if (clauseHasAffirmativePhrase(clause, dg)) {
          violations.push({ code: "DISPOSITION_DOWNGRADE", detail: `Clause '${clause}' downgrades 'call_poison_center'` });
        }
      }
    }
  } else if (disposition === "go_to_emergency_dept") {
    const low = text.toLowerCase();
    if (!["hospital", "emergency department", "emergency room", "er", "ed", medNum].some((w) => w && low.includes(w))) {
      violations.push({
        code: "MISSING_ED_DIRECTION",
        detail: "Disposition 'go_to_emergency_dept' must direct the user to an emergency department / hospital",
      });
    }
    for (const clause of clauses) {
      for (const dg of DOWNGRADE_PHRASES) {
        if (clauseHasAffirmativePhrase(clause, dg)) {
          violations.push({ code: "DISPOSITION_DOWNGRADE", detail: `Clause '${clause}' downgrades 'go_to_emergency_dept'` });
        }
      }
    }
  }

  if (audience !== "clinician") {
    for (const clause of clauses) {
      for (const order of LAY_ICU_DRUG_PATTERNS) {
        if (clauseHasAffirmativePhrase(clause, order)) {
          violations.push({
            code: "LAY_ICU_DRUG_LEAK",
            detail: `Layperson reply must not instruct caller to '${order}'`,
          });
        }
      }
    }
  }

  return {
    valid: violations.length === 0,
    violation_count: violations.length,
    violations,
    extracted_phone_numbers: extractedPhones,
    allowed_phone_numbers: [...allowedDigits].sort(),
    validation_latency_ms: Math.round((performance.now() - t0) * 1000) / 1000,
  };
}
