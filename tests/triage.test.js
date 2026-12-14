import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { compileKnowledgeBase, triage, normalize, URGENCY_ORDER } from "../web/triage.js";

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
    for (const id of scenario.routes ?? []) assert.ok(result.routes.includes(id), `missing route ${id}: ${detail}`);
    for (const id of scenario.out_of_scope ?? []) assert.ok(result.outOfScope.includes(id), `missing out of scope ${id}: ${detail}`);
    if (scenario.no_red_flags) assert.deepEqual(result.redFlags, [], detail);
    if (scenario.fallback) assert.equal(result.usedFallback, true, detail);
  });
}
