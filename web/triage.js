// Deterministic triage engine. Pure functions, no I/O: the same module runs in
// the browser (offline) and in the server (as a floor under the language model).
//
// Design invariants:
//  - The result is never "no action needed": the lowest urgency is "advice",
//    which still ends with calling the poison centre.
//  - Any red flag forces "emergency".
//  - Text that matches no topic falls back to "urgent" (unknown substance).
//  - Matching errs towards escalation; the only de-escalating mechanism is the
//    negation window in front of a red flag phrase ("not unconscious").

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

const SHORT_KEYWORD_LENGTH = 4;
const SHORT_KEYWORD_SUFFIXES = ["", "s", "es", "e", "n", "en"];
const NEGATION_TOKENS = new Set([
  "no", "not", "never", "without", "isn", "doesn", "don", "wasn", "didn", "hasn", "neither", "nor",
  "kein", "keine", "keinen", "keiner", "keinem", "keinerlei", "nicht", "ohne", "nie", "niemals", "weder", "noch",
]);
const NEGATION_WINDOW_TOKENS = 3;

function compileKeyword(raw) {
  const anywhere = raw.startsWith("*");
  const body = normalize(anywhere ? raw.slice(1) : raw).trim();
  return { body, anywhere };
}

// All occurrences of one compiled keyword in normalised text, as [start, end).
function findKeyword(text, keyword) {
  const spans = [];
  const { body, anywhere } = keyword;
  if (!body) return spans;
  let from = 0;
  for (;;) {
    const at = text.indexOf(body, from);
    if (at < 0) break;
    from = at + 1;
    const end = at + body.length;
    if (!anywhere && text[at - 1] !== " ") continue;
    if (body.length <= SHORT_KEYWORD_LENGTH) {
      // Short keywords must be a whole word, apart from an inflection suffix.
      const restEnd = text.indexOf(" ", end);
      const rest = text.slice(end, restEnd < 0 ? text.length : restEnd);
      if (!SHORT_KEYWORD_SUFFIXES.includes(rest)) continue;
      if (anywhere && text[at - 1] !== " ") continue;
    }
    spans.push([at, end]);
  }
  return spans;
}

function isNegated(text, start) {
  const before = text.slice(0, start).trim().split(" ");
  return before.slice(-NEGATION_WINDOW_TOKENS).some((token) => NEGATION_TOKENS.has(token));
}

function allKeywords(entry) {
  const keywords = entry.keywords ?? {};
  return Object.values(keywords).flat();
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

function collectMatches(text, compiledEntries, { skipNegated }) {
  const matches = [];
  for (const { entry, keywords } of compiledEntries) {
    for (const keyword of keywords) {
      for (const [start, end] of findKeyword(text, keyword)) {
        if (skipNegated && isNegated(text, start)) continue;
        matches.push({ id: entry.id, entry, start, end });
      }
    }
  }
  return matches;
}

// Drops a match whose span lies strictly inside a longer match of another
// entry: "dishwasher tablet" must not also count as "tablet".
function dropContainedMatches(matches) {
  return matches.filter((inner) => !matches.some((outer) =>
    outer.id !== inner.id &&
    outer.start <= inner.start && inner.end <= outer.end &&
    (outer.end - outer.start) > (inner.end - inner.start)));
}

function rankById(matches) {
  const best = new Map();
  for (const match of matches) {
    const length = match.end - match.start;
    const known = best.get(match.id);
    if (!known || length > known.length) best.set(match.id, { entry: match.entry, length });
  }
  return [...best.values()].sort((a, b) =>
    URGENCY_ORDER.indexOf(b.entry.urgency ?? "advice") - URGENCY_ORDER.indexOf(a.entry.urgency ?? "advice") ||
    b.length - a.length);
}

// input: { text: string, checkedRedFlags?: string[], routes?: string[] }
// output: { urgency, redFlags: id[], topics: id[], routes: id[], outOfScope: id[],
//           usedFallback: boolean }
export function triage(compiled, input) {
  const text = normalize(input.text);
  const hasText = text.trim().length > 0;

  const redFlagIds = new Set(input.checkedRedFlags ?? []);
  for (const match of collectMatches(text, compiled.redFlags, { skipNegated: true })) redFlagIds.add(match.id);

  const topicMatches = collectMatches(text, compiled.topics, { skipNegated: false });
  const routeMatches = collectMatches(text, compiled.routes, { skipNegated: false });
  // Containment is judged over topics and routes together ("gas heater" is a
  // carbon monoxide topic match and also contains the route keyword "gas").
  const kept = dropContainedMatches([
    ...topicMatches.map((m) => ({ ...m, kind: "topic" })),
    ...routeMatches.map((m) => ({ ...m, id: "route:" + m.id, kind: "route" })),
  ]);
  const topics = rankById(kept.filter((m) => m.kind === "topic")).map((r) => r.entry.id);
  const routeIds = new Set(input.routes ?? []);
  for (const match of kept.filter((m) => m.kind === "route")) routeIds.add(match.entry.id);
  const routes = compiled.knowledgeBase.routes.map((r) => r.id).filter((id) => routeIds.has(id));

  if (redFlagIds.has("intentional") && !topics.includes("self_harm")) topics.unshift("self_harm");

  const outOfScope = compiled.outOfScope
    .filter(({ keywords }) => keywords.some((keyword) => findKeyword(text, keyword).length > 0))
    .map(({ id }) => id);

  const usedFallback = topics.length === 0 && (hasText || routes.length > 0);

  let urgency = "advice";
  const byId = (list, id) => list.find((entry) => entry.id === id);
  for (const id of topics) urgency = maxUrgency(urgency, byId(compiled.knowledgeBase.topics, id).urgency);
  for (const id of routes) urgency = maxUrgency(urgency, byId(compiled.knowledgeBase.routes, id).urgency);
  if (usedFallback) urgency = maxUrgency(urgency, compiled.knowledgeBase.fallback.urgency);
  if (redFlagIds.size > 0) urgency = "emergency";

  return {
    urgency,
    redFlags: compiled.knowledgeBase.red_flags.map((f) => f.id).filter((id) => redFlagIds.has(id)),
    topics,
    routes,
    outOfScope,
    usedFallback,
  };
}

// Resolves ids of a triage result to knowledge base entries for display.
export function describe(compiled, result) {
  const kb = compiled.knowledgeBase;
  const find = (list, id) => list.find((entry) => entry.id === id);
  return {
    redFlags: result.redFlags.map((id) => find(kb.red_flags, id)),
    topics: result.topics.map((id) => find(kb.topics, id)),
    routes: result.routes.map((id) => find(kb.routes, id)),
    fallback: result.usedFallback ? kb.fallback : null,
    outOfScope: result.outOfScope.map((id) => kb.out_of_scope[id]),
  };
}
