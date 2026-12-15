// Deterministic triage engine. Pure functions, no I/O: the same module runs in
// the browser (offline) and in the server (as a floor under the language model).
//
// Design invariants:
//  - The result is never "no action needed": the lowest urgency is "advice",
//    which still ends with calling the poison centre.
//  - Any red flag forces "emergency".
//  - Text that matches no topic falls back to "urgent" (unknown substance).
//  - Matching errs towards escalation; the only de-escalating mechanism is the
//    negation window in front of a red flag phrase ("not unconscious"), and
//    every match it suppresses is reported in the result's trace.

export const URGENCY_ORDER = ["advice", "urgent", "emergency"];

export function maxUrgency(a, b) {
  return URGENCY_ORDER.indexOf(a) >= URGENCY_ORDER.indexOf(b) ? a : b;
}

// Lower case, German transliteration (ä→ae, ö→oe, ü→ue, ß→ss), other
// diacritics removed, every run of non-alphanumerics becomes one space.
// The result is padded with one space on both sides.
export function normalize(text) {
  const lowered = String(text ?? "").toLowerCase()
    .replace(/ä/g, "ae").replace(/ö/g, "oe").replace(/ü/g, "ue").replace(/ß/g, "ss")
    .normalize("NFD").replace(/[̀-ͯ]/g, "");
  return " " + lowered.replace(/[^a-z0-9]+/g, " ").trim() + " ";
}

// Clause separators: comma, semicolon, colon, exclamation and question mark,
// line break, and a full stop that ends a word ("K.-o.-Tropfen" is not split).
const CLAUSE_SEPARATOR = /[,;:!?\n]+|\.(?=\s|$)/;

// Normalised text plus the offsets at which a new clause starts. A negation
// word never reaches across a clause boundary: in "No, he's not breathing"
// the "no" answers a question and negates nothing that follows.
export function normalizeWithClauses(text) {
  let normalized = " ";
  const clauseStarts = [0];
  for (const clause of String(text ?? "").split(CLAUSE_SEPARATOR)) {
    const part = normalize(clause).trim();
    if (!part) continue;
    if (normalized.length > 1) clauseStarts.push(normalized.length);
    normalized += part + " ";
  }
  return { text: normalized, clauseStarts };
}

const SHORT_KEYWORD_LENGTH = 4;
const SHORT_KEYWORD_SUFFIXES = ["", "s", "es", "e", "n", "en"];

// Negation words, by how far in front of a red flag phrase they still negate
// it, counted in tokens within the same clause.
//  - Verb negators ("is not unconscious", "ist nicht mehr bewusstlos"): 3.
//  - Determiners ("no seizure", "keine starke Atemnot", "without"): 2, so that
//    "No he is not breathing" is not read as a negated "not breathing".
//  - Second halves of correlatives ("nor", German "noch") negate only when the
//    first half ("neither", "weder") stands earlier in the clause. German
//    "noch" alone means "still": "noch bewusstlos" is an emergency.
const VERB_NEGATORS = new Set([
  "not", "never", "isn", "doesn", "don", "wasn", "didn", "hasn", "aren", "weren",
  "nicht", "nie", "niemals",
]);
const DETERMINER_NEGATORS = new Set([
  "no", "without", "neither",
  "kein", "keine", "keinen", "keiner", "keinem", "keinerlei", "ohne", "weder",
]);
const CORRELATIVE_SECOND = new Map([["nor", "neither"], ["noch", "weder"]]);
const VERB_NEGATION_WINDOW = 3;
const DETERMINER_NEGATION_WINDOW = 2;

function compileKeyword(raw) {
  const anywhere = raw.startsWith("*");
  const body = normalize(anywhere ? raw.slice(1) : raw).trim();
  return { raw, body, anywhere };
}

// All occurrences of one compiled keyword in normalised text, as [start, end).
// A plain keyword matches at the start of a word; one of SHORT_KEYWORD_LENGTH
// characters or fewer must in addition be a whole word apart from an
// inflection suffix ("gas" must not match "gasoline"). A starred keyword
// matches anywhere inside a word, whatever its length: the star is the
// editor's explicit choice for German compounds ("*pilz" in "Giftpilz").
export function findKeyword(text, keyword) {
  const spans = [];
  const { body, anywhere } = keyword;
  if (!body) return spans;
  let from = 0;
  for (;;) {
    const at = text.indexOf(body, from);
    if (at < 0) break;
    from = at + 1;
    const end = at + body.length;
    if (!anywhere) {
      if (text[at - 1] !== " ") continue;
      if (body.length <= SHORT_KEYWORD_LENGTH) {
        const restEnd = text.indexOf(" ", end);
        const rest = text.slice(end, restEnd < 0 ? text.length : restEnd);
        if (!SHORT_KEYWORD_SUFFIXES.includes(rest)) continue;
      }
    }
    spans.push([at, end]);
  }
  return spans;
}

// The negation word that suppresses a phrase starting at `start`, or null.
function negatorOf(text, clauseStarts, start) {
  let clauseStart = 0;
  for (const offset of clauseStarts) {
    if (offset <= start) clauseStart = offset;
  }
  const tokens = text.slice(clauseStart, start).trim().split(" ").filter(Boolean);
  for (let distance = 1; distance <= Math.min(VERB_NEGATION_WINDOW, tokens.length); distance += 1) {
    const token = tokens[tokens.length - distance];
    if (VERB_NEGATORS.has(token)) return token;
    if (distance <= DETERMINER_NEGATION_WINDOW) {
      if (DETERMINER_NEGATORS.has(token)) return token;
      const firstHalf = CORRELATIVE_SECOND.get(token);
      if (firstHalf && tokens.slice(0, tokens.length - distance).includes(firstHalf)) return token;
    }
  }
  return null;
}

function allKeywords(entry) {
  return Object.values(entry.keywords ?? {}).flat();
}

// Compiles the knowledge base once. Keywords of every language are merged:
// people mix languages and product names.
export function compileKnowledgeBase(knowledgeBase) {
  const compile = (entries) => entries.map((entry) => ({
    entry,
    keywords: allKeywords(entry).map(compileKeyword),
  }));
  return {
    knowledgeBase,
    redFlags: compile(knowledgeBase.red_flags),
    routes: compile(knowledgeBase.routes),
    topics: compile(knowledgeBase.topics),
    outOfScope: Object.entries(knowledgeBase.out_of_scope ?? {}).map(([id, entry]) => ({
      id, entry, keywords: allKeywords(entry).map(compileKeyword),
    })),
  };
}

function collectMatches(text, compiledEntries, kind) {
  const matches = [];
  for (const { entry, keywords } of compiledEntries) {
    for (const keyword of keywords) {
      for (const [start, end] of findKeyword(text, keyword)) {
        matches.push({ kind, id: entry.id, entry, keyword: keyword.raw, start, end, suppressedBy: null });
      }
    }
  }
  return matches;
}

// Marks a match whose span lies strictly inside a longer match of another
// entry: "dishwasher tablet" must not also count as "tablet".
function markContainedMatches(matches) {
  for (const inner of matches) {
    const outer = matches.find((other) =>
      (other.kind !== inner.kind || other.id !== inner.id) &&
      other.start <= inner.start && inner.end <= other.end &&
      (other.end - other.start) > (inner.end - inner.start));
    if (outer) inner.suppressedBy = { reason: "contained", in: `${outer.kind}:${outer.id}` };
  }
}

function rankTopics(matches) {
  const best = new Map();
  for (const match of matches) {
    const length = match.end - match.start;
    const known = best.get(match.id);
    if (!known || length > known.length) best.set(match.id, { entry: match.entry, length });
  }
  return [...best.values()].sort((a, b) =>
    URGENCY_ORDER.indexOf(b.entry.urgency) - URGENCY_ORDER.indexOf(a.entry.urgency) || b.length - a.length)
    .map((ranked) => ranked.entry.id);
}

// input: { text: string, checkedRedFlags?: string[], routes?: string[] }
// output: { urgency, redFlags: id[], topics: id[], routes: id[], outOfScope: id[],
//           usedFallback: boolean, trace: match[] }
// trace lists every keyword match as { kind, id, keyword, start, end,
// suppressedBy }, offsets into the normalised text; suppressedBy is null for a
// match that counted, { reason: "negation", by } for a red flag phrase behind
// a negation word, { reason: "contained", in } for a match inside a longer one.
export function triage(compiled, input) {
  const { text, clauseStarts } = normalizeWithClauses(input.text);
  const hasText = text.trim().length > 0;
  const kb = compiled.knowledgeBase;

  const redFlagMatches = collectMatches(text, compiled.redFlags, "red_flag");
  for (const match of redFlagMatches) {
    const by = negatorOf(text, clauseStarts, match.start);
    if (by) match.suppressedBy = { reason: "negation", by };
  }
  const redFlagIds = new Set(input.checkedRedFlags ?? []);
  for (const match of redFlagMatches) {
    if (!match.suppressedBy) redFlagIds.add(match.id);
  }

  // Containment is judged over topics and routes together ("gas heater" is a
  // carbon monoxide topic match and also contains the route keyword "gas").
  const contentMatches = [
    ...collectMatches(text, compiled.topics, "topic"),
    ...collectMatches(text, compiled.routes, "route"),
  ];
  markContainedMatches(contentMatches);
  const counted = contentMatches.filter((match) => !match.suppressedBy);
  const topics = rankTopics(counted.filter((match) => match.kind === "topic"));
  const routeIds = new Set(input.routes ?? []);
  for (const match of counted) {
    if (match.kind === "route") routeIds.add(match.id);
  }
  const routes = kb.routes.map((route) => route.id).filter((id) => routeIds.has(id));

  // A red flag may name a topic that it brings with it (adds_topic in the
  // knowledge base): an intentional ingestion always shows the self-harm entry.
  for (const flag of kb.red_flags) {
    if (flag.adds_topic && redFlagIds.has(flag.id) && !topics.includes(flag.adds_topic)) topics.unshift(flag.adds_topic);
  }

  const outOfScope = compiled.outOfScope
    .filter(({ keywords }) => keywords.some((keyword) => findKeyword(text, keyword).length > 0))
    .map(({ id }) => id);

  const usedFallback = topics.length === 0 && (hasText || routes.length > 0);

  let urgency = "advice";
  const byId = (list, id) => list.find((entry) => entry.id === id);
  for (const id of topics) urgency = maxUrgency(urgency, byId(kb.topics, id).urgency);
  for (const id of routes) urgency = maxUrgency(urgency, byId(kb.routes, id).urgency);
  if (usedFallback) urgency = maxUrgency(urgency, kb.fallback.urgency);
  if (redFlagIds.size > 0) urgency = "emergency";

  return {
    urgency,
    redFlags: kb.red_flags.map((flag) => flag.id).filter((id) => redFlagIds.has(id)),
    topics,
    routes,
    outOfScope,
    usedFallback,
    trace: [...redFlagMatches, ...contentMatches].map(({ kind, id, keyword, start, end, suppressedBy }) =>
      ({ kind, id, keyword, start, end, suppressedBy })),
  };
}

export const DEFAULT_EMERGENCY_NUMBER = "112";

// Replaces the {emergency} placeholder in every string of a value (string,
// array or object) by the emergency number to show; returns a new value.
export function fillEmergencyNumber(value, emergencyNumber = DEFAULT_EMERGENCY_NUMBER) {
  if (typeof value === "string") return value.replaceAll("{emergency}", emergencyNumber);
  if (Array.isArray(value)) return value.map((item) => fillEmergencyNumber(item, emergencyNumber));
  if (value !== null && typeof value === "object") {
    return Object.fromEntries(Object.entries(value).map(([key, item]) => [key, fillEmergencyNumber(item, emergencyNumber)]));
  }
  return value;
}

// Resolves ids of a triage result to knowledge base entries for display, with
// the emergency number of the person's country filled into the texts.
export function describe(compiled, result, { emergencyNumber = DEFAULT_EMERGENCY_NUMBER } = {}) {
  const kb = compiled.knowledgeBase;
  const find = (list, id) => list.find((entry) => entry.id === id);
  return fillEmergencyNumber({
    redFlags: result.redFlags.map((id) => find(kb.red_flags, id)),
    topics: result.topics.map((id) => find(kb.topics, id)),
    routes: result.routes.map((id) => find(kb.routes, id)),
    fallback: result.usedFallback ? kb.fallback : null,
    outOfScope: result.outOfScope.map((id) => kb.out_of_scope[id]),
  }, emergencyNumber);
}
