import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  compileKnowledgeBase, triage, describe, fillEmergencyNumber, normalize, normalizeWithClauses, findKeyword, URGENCY_ORDER,
} from "../web/triage.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const readJson = (relative) => JSON.parse(fs.readFileSync(path.join(here, relative), "utf8"));
const knowledgeBase = readJson("../data/knowledge_base.json");
const compiled = compileKnowledgeBase(knowledgeBase);
const { cases } = readJson("triage_cases.json");

test("normalize transliterates German and strips punctuation", () => {
  assert.equal(normalize("Spülmittel, Größe & K.-o.-Tropfen!"), " spuelmittel groesse k o tropfen ");
});

test("knowledge base is complete in both languages", () => {
  const languages = ["en", "de"];
  const entries = [...knowledgeBase.topics, ...knowledgeBase.routes, knowledgeBase.fallback];
  for (const entry of entries) {
    assert.ok(URGENCY_ORDER.includes(entry.urgency), `${entry.id}: urgency`);
    for (const language of languages) {
      for (const field of ["do", "do_not"]) {
        assert.ok(entry[field]?.[language]?.length > 0, `${entry.id}: ${field}.${language}`);
      }
      assert.equal(entry.do.en.length, entry.do.de.length, `${entry.id}: do has equal length in en and de`);
      assert.equal(entry.do_not.en.length, entry.do_not.de.length, `${entry.id}: do_not has equal length in en and de`);
    }
  }
  for (const flag of knowledgeBase.red_flags) {
    for (const language of languages) {
      assert.ok(flag.label[language], `${flag.id}: label.${language}`);
      assert.ok(flag.keywords[language].length > 0, `${flag.id}: keywords.${language}`);
    }
  }
  const ids = knowledgeBase.topics.map((topic) => topic.id);
  assert.equal(new Set(ids).size, ids.length, "topic ids are unique");
});

test("no first aid text tells anyone to induce vomiting", () => {
  const entries = [...knowledgeBase.topics, ...knowledgeBase.routes, knowledgeBase.fallback];
  for (const entry of entries) {
    for (const line of [...entry.do.en, ...entry.do.de]) {
      assert.doesNotMatch(line, /\b(induce vomiting|make (him|her|them|the (person|child)) vomit)\b/i, entry.id);
      assert.doesNotMatch(line, /erbrechen auslösen/i, entry.id);
    }
  }
});

test("every topic and route has title or label, watch_for and known keyword languages", () => {
  const languages = ["en", "de"];
  for (const topic of [...knowledgeBase.topics, knowledgeBase.fallback]) {
    for (const language of languages) {
      assert.ok(topic.title?.[language], `${topic.id}: title.${language}`);
      assert.ok(topic.watch_for?.[language]?.length > 0, `${topic.id}: watch_for.${language}`);
    }
    assert.equal(topic.watch_for.en.length, topic.watch_for.de.length, `${topic.id}: watch_for has equal length in en and de`);
    assert.ok(topic.sources?.length > 0, `${topic.id}: sources`);
  }
  for (const route of knowledgeBase.routes) {
    for (const language of languages) assert.ok(route.label?.[language], `${route.id}: label.${language}`);
  }
  const withKeywords = [...knowledgeBase.topics, ...knowledgeBase.routes, ...knowledgeBase.red_flags, ...Object.values(knowledgeBase.out_of_scope)];
  for (const entry of withKeywords) {
    assert.deepEqual(Object.keys(entry.keywords).sort(), ["de", "en"], `${entry.id ?? "out_of_scope"}: keyword languages`);
  }
});

test("no text names an emergency number literally; {emergency} is the only placeholder", () => {
  const { red_flags: flags, routes, topics, general_rules: rules, fallback, urgency_levels: levels, out_of_scope: outOfScope } = knowledgeBase;
  const strip = ({ keywords, sources, source_check: sourceCheck, ...rest }) => rest;
  const text = JSON.stringify([flags.map(strip), routes.map(strip), topics.map(strip), strip(rules), strip(fallback), levels, Object.values(outOfScope).map(strip)]);
  assert.doesNotMatch(text, /(?<![\d.,])(110|112|113|118|144|999|911)(?![\d.,])/);
  const placeholders = new Set(text.match(/\{[^{}"]*\}/g));
  assert.deepEqual([...placeholders], ["{emergency}"]);
});

test("describe fills the emergency number of the country", () => {
  const result = triage(compiled, { text: "Er ist bewusstlos nach Methadon" });
  const swiss = JSON.stringify(describe(compiled, result, { emergencyNumber: "144" }));
  assert.match(swiss, /Jetzt 144 anrufen/);
  assert.doesNotMatch(swiss, /\{emergency\}|112/);
  assert.match(JSON.stringify(describe(compiled, result)), /Jetzt 112 anrufen/);
  assert.equal(fillEmergencyNumber("call {emergency}, then {emergency}"), "call 112, then 112");
  assert.doesNotMatch(JSON.stringify(knowledgeBase.topics[0]), /144/, "the knowledge base itself is not modified");
});

test("review state is structured", () => {
  const { review } = knowledgeBase;
  assert.ok(["draft", "reviewed"].includes(review.state));
  if (review.state === "reviewed") {
    assert.ok(review.reviewed_by && review.reviewed_on, "a reviewed knowledge base names its reviewer and date");
    assert.equal(review.reviewed_version, knowledgeBase.version, "the review covers the current version");
  }
});

test("every id a red flag adds is a topic; a topic without keywords is reachable through a red flag", () => {
  const topicIds = new Set(knowledgeBase.topics.map((topic) => topic.id));
  const added = new Set();
  for (const flag of knowledgeBase.red_flags) {
    if (flag.adds_topic === undefined) continue;
    assert.ok(topicIds.has(flag.adds_topic), `${flag.id}: adds_topic ${flag.adds_topic}`);
    added.add(flag.adds_topic);
  }
  for (const topic of knowledgeBase.topics) {
    const keywordCount = topic.keywords.en.length + topic.keywords.de.length;
    assert.ok(keywordCount > 0 || added.has(topic.id), `${topic.id} cannot be reached`);
  }
});

test("a starred keyword matches inside a compound, whatever its length", () => {
  const entries = [...knowledgeBase.topics, ...knowledgeBase.routes, ...knowledgeBase.red_flags];
  let starred = 0;
  for (const entry of entries) {
    for (const raw of Object.values(entry.keywords).flat()) {
      if (!raw.startsWith("*")) continue;
      starred += 1;
      const body = normalize(raw.slice(1)).trim();
      assert.equal(findKeyword(` xx${body}yy `, { raw, body, anywhere: true }).length, 1, `${entry.id}: ${raw}`);
    }
  }
  assert.ok(starred > 50);
});

test("clause boundaries: punctuation splits, a dot inside a word does not", () => {
  assert.deepEqual(normalizeWithClauses("No, he is ill. K.-o.-Tropfen!"), { text: " no he is ill k o tropfen ", clauseStarts: [0, 4, 14] });
  assert.deepEqual(normalizeWithClauses(""), { text: " ", clauseStarts: [0] });
});

test("trace reports matches suppressed by negation and by containment", () => {
  const negated = triage(compiled, { text: "Er ist nicht bewusstlos, hat aber Spülmittel getrunken" });
  const suppressed = negated.trace.find((match) => match.kind === "red_flag" && match.id === "unresponsive");
  assert.deepEqual(suppressed.suppressedBy, { reason: "negation", by: "nicht" });
  const contained = triage(compiled, { text: "he bit into a dishwasher tablet" });
  const tablet = contained.trace.find((match) => match.id === "medicine_unknown" && match.keyword === "tablet");
  assert.deepEqual(tablet.suppressedBy, { reason: "contained", in: "topic:corrosive" });
  assert.ok(contained.trace.some((match) => match.id === "corrosive" && match.suppressedBy === null));
});

test("empty input yields the lowest level and no fallback", () => {
  const result = triage(compiled, { text: "" });
  assert.equal(result.urgency, "advice");
  assert.equal(result.usedFallback, false);
});

test("a ticked red flag forces emergency", () => {
  const result = triage(compiled, { text: "Kind hat Spülmittel getrunken", checkedRedFlags: ["seizure"] });
  assert.equal(result.urgency, "emergency");
});

for (const scenario of cases) {
  test(`triage: ${scenario.text}`, () => {
    const result = triage(compiled, { text: scenario.text });
    const detail = JSON.stringify(result);
    assert.equal(result.urgency, scenario.urgency, detail);
    for (const id of scenario.topics ?? []) assert.ok(result.topics.includes(id), `missing topic ${id}: ${detail}`);
    for (const id of scenario.absent_topics ?? []) assert.ok(!result.topics.includes(id), `unexpected topic ${id}: ${detail}`);
    for (const id of scenario.red_flags ?? []) assert.ok(result.redFlags.includes(id), `missing red flag ${id}: ${detail}`);
    for (const id of scenario.absent_red_flags ?? []) assert.ok(!result.redFlags.includes(id), `unexpected red flag ${id}: ${detail}`);
    for (const id of scenario.routes ?? []) assert.ok(result.routes.includes(id), `missing route ${id}: ${detail}`);
    for (const id of scenario.out_of_scope ?? []) assert.ok(result.outOfScope.includes(id), `missing out of scope ${id}: ${detail}`);
    if (scenario.no_red_flags) assert.deepEqual(result.redFlags, [], detail);
    if (scenario.fallback) assert.equal(result.usedFallback, true, detail);
  });
}
