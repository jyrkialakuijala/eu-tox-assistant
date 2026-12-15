import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { compileKnowledgeBase, triage } from "../web/triage.js";
import { allowedNumberDigits, findCountry } from "../web/poison_centres.js";
import {
  askAssistant, buildContextMessage, buildSystemPrompt, describePoisonCentre, hasUnknownTelephoneNumber,
  knowledgeBaseQuantities, validateHistory, MAX_MESSAGES, MAX_MESSAGE_CHARACTERS,
} from "../server/assistant.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const readJson = (relative) => JSON.parse(fs.readFileSync(path.join(here, relative), "utf8"));
const knowledgeBase = readJson("../data/knowledge_base.json");
const directory = readJson("../data/poison_centres.json");
const compiled = compileKnowledgeBase(knowledgeBase);
const knownQuantities = knowledgeBaseQuantities(knowledgeBase);
const austria = findCountry(directory, "AT");

// A stand-in for the model client: records the request, returns a canned response.
function stubClient(response) {
  const calls = [];
  const create = async (request) => {
    calls.push(request);
    if (response instanceof Error) throw response;
    return response;
  };
  return { calls, beta: { messages: { create } } };
}

const modelReply = (fields, extra = {}) => ({
  stop_reason: "end_turn",
  usage: { input_tokens: 100, cache_read_input_tokens: 9000, output_tokens: 50 },
  content: [{ type: "text", text: JSON.stringify({ urgency: "advice", reply: "Bitte rufen Sie an.", follow_up_question: "", topic_ids: [], ...fields }) }],
  ...extra,
});

function ask(text, response, country = austria) {
  const history = [{ role: "user", content: text }];
  const deterministic = triage(compiled, { text });
  const client = stubClient(response);
  return askAssistant({
    systemPrompt: buildSystemPrompt(knowledgeBase), history, language: "de", countryEntry: country, deterministic, knownQuantities, client,
  }).then((answer) => ({ answer, deterministic, client }));
}

test("telephone number check", () => {
  const allowed = allowedNumberDigits(austria);
  const unknown = (reply) => hasUnknownTelephoneNumber(reply, allowed, knownQuantities);
  assert.equal(unknown("Rufen Sie die Vergiftungsinformationszentrale an: 01 406 43 43."), false);
  assert.equal(unknown("Rufen Sie +43 1 406 43 43 an."), false);
  assert.equal(unknown("Rufen Sie 112 oder 144."), false);
  assert.equal(unknown("Rufen Sie 01 406 43 44 an."), true, "one digit off");
  assert.equal(unknown("Rufen Sie 0800 123 456 an."), true, "invented number");
  assert.equal(unknown("Rufen Sie 116 117 an."), true, "a real number of another service that the directory does not allow");
  assert.equal(unknown("Rufen Sie 4343 406 an."), true, "digits that occur in an allowed number, rearranged");
  assert.equal(unknown("Give 10 mL every 10 minutes, at most 6 times, for 15 minutes."), false, "small quantities");
  assert.equal(unknown("Published in 2021."), true, "digits of source URLs and dates are not quantities of the knowledge base");
  assert.equal(hasUnknownTelephoneNumber("20 Tabletten zu 500 mg", allowed, new Set(["500"])), false, "a known quantity");
  assert.equal(hasUnknownTelephoneNumber("20 Tabletten zu 500 mg", allowed, new Set()), true);
  assert.equal(unknown("Symptoms can appear after 6-12 hours or 24 h."), false);
  assert.equal(unknown("Wait 999 seconds."), true, "a three-digit number unknown to the knowledge base");
});

test("the model never sees provenance text or numbers that must not be dialled", () => {
  const spain = describePoisonCentre(findCountry(directory, "ES"));
  assert.match(spain, /91 562 04 20/);
  assert.doesNotMatch(spain, /914 112 676/);
  const netherlands = describePoisonCentre(findCountry(directory, "NL"));
  assert.doesNotMatch(netherlands, /755 8000|274 88 88/);
  assert.match(netherlands, /no poison line for the public/);
  assert.match(describePoisonCentre(findCountry(directory, "CH")), /call 144/);
  assert.match(describePoisonCentre(findCountry(directory, "IE")), /Outside these hours/);
  assert.match(describePoisonCentre(findCountry(directory, "DE")), /responsible for Berlin, Brandenburg/);
  assert.match(describePoisonCentre(null), /without a number/);
});

test("a line with limited hours is marked closed outside them", () => {
  const ireland = findCountry(directory, "IE");
  const at = (iso) => Date.parse(iso) / 1000;
  assert.match(describePoisonCentre(ireland, { nowSeconds: at("2027-01-15T23:30:00Z") }), /CLOSED at this moment/);
  assert.doesNotMatch(describePoisonCentre(ireland, { nowSeconds: at("2027-01-15T12:00:00Z") }), /CLOSED/);
  assert.doesNotMatch(describePoisonCentre(ireland), /CLOSED/);
  assert.doesNotMatch(describePoisonCentre(austria, { nowSeconds: at("2027-01-15T03:00:00Z") }), /CLOSED/);
});

test("crisis lines reach the model only for an intentional ingestion", () => {
  const plain = triage(compiled, { text: "Kind hat Spülmittel getrunken" });
  const intentional = triage(compiled, { text: "Ich habe absichtlich Tabletten genommen" });
  const context = (deterministic) => buildContextMessage({ language: "de", countryEntry: austria, deterministic });
  assert.doesNotMatch(context(plain), /Telefonseelsorge/);
  assert.match(context(intentional), /Telefonseelsorge[^.]*142/);
  const romania = buildContextMessage({ language: "en", countryEntry: findCountry(directory, "RO"), deterministic: intentional });
  assert.match(romania, /0800 801 200 \(Vineri/, "limited hours of a crisis line are given");
  const bulgaria = buildContextMessage({ language: "en", countryEntry: findCountry(directory, "BG"), deterministic: intentional });
  assert.match(bulgaria, /No emotional support line is recorded/);
  assert.doesNotMatch(context(plain), /"trace"/, "the keyword trace is not sent to the model");
});

test("source records and review bookkeeping are not sent to the model", () => {
  const prompt = buildSystemPrompt(knowledgeBase);
  assert.doesNotMatch(prompt, /https:\/\/|source_check|source_quote|not_confirmed_by_a_source/);
  assert.match(prompt, /Knopfbatterie/);
  assert.ok(knowledgeBase.topics.every((topic) => topic.sources.length > 0 && topic.sources.every((source) => /^https:\/\//.test(source.url) && source.issuer)));
  assert.ok(knowledgeBase.topics.every((topic) => topic.source_check?.checked_on));
});

test("the prompt names the review state of the knowledge base", () => {
  assert.match(buildSystemPrompt(knowledgeBase), knowledgeBase.review.state === "reviewed" ? /reviewed by a clinical toxicologist/ : /DRAFT/);
  const reviewed = { ...knowledgeBase, review: { state: "reviewed", reviewed_by: "A. Reviewer", reviewed_on: "2027-01-01", reviewed_version: knowledgeBase.version } };
  assert.match(buildSystemPrompt(reviewed), /reviewed by a clinical toxicologist/);
  assert.doesNotMatch(buildSystemPrompt(reviewed), /DRAFT/);
});

test("history validation", () => {
  const user = (content) => ({ role: "user", content });
  const assistant = (content) => ({ role: "assistant", content });
  assert.deepEqual(validateHistory([user("  a  ")]), [user("a")]);
  assert.ok(validateHistory([user("a"), assistant("b"), user("c")]));
  assert.equal(validateHistory([]), null);
  assert.equal(validateHistory("text"), null);
  assert.equal(validateHistory([assistant("a")]), null, "must start with the user");
  assert.equal(validateHistory([user("a"), assistant("b")]), null, "must end with the user");
  assert.equal(validateHistory([user("a"), user("b")]), null, "roles must alternate");
  assert.equal(validateHistory([{ role: "system", content: "x" }]), null);
  assert.equal(validateHistory([user("x".repeat(MAX_MESSAGE_CHARACTERS + 1))]), null);
  assert.equal(validateHistory([user(" ")]), null);
  assert.equal(validateHistory(Array.from({ length: MAX_MESSAGES + 1 }, (_, index) => (index % 2 ? assistant("b") : user("a")))), null);
});

test("the model cannot lower the deterministic urgency, and can raise it", async () => {
  const lowered = await ask("Er ist bewusstlos nach Tabletten", modelReply({ urgency: "advice" }));
  assert.equal(lowered.deterministic.urgency, "emergency");
  assert.equal(lowered.answer.available, true);
  assert.equal(lowered.answer.urgency, "emergency");
  const raised = await ask("Kind hat Spülmittel getrunken", modelReply({ urgency: "emergency" }));
  assert.equal(raised.deterministic.urgency, "advice");
  assert.equal(raised.answer.urgency, "emergency");
  assert.deepEqual(raised.answer.usage, { inputTokens: 9100, outputTokens: 50 });
});

test("the model may repeat a quantity from the person's own message, not another one", async () => {
  const text = "Sie hat 20 Tabletten Paracetamol 500 mg genommen";
  const repeated = await ask(text, modelReply({ urgency: "urgent", reply: "20 Tabletten zu 500 mg: bitte jetzt 01 406 43 43 anrufen." }));
  assert.equal(repeated.answer.available, true);
  const other = await ask(text, modelReply({ urgency: "urgent", reply: "Das sind weniger als 1000 mg, kein Problem." }));
  assert.equal(other.answer.reason, "unknown_telephone_number");
});

test("the request carries the cached system prompt and the context as the last message", async () => {
  const { client } = await ask("Kind hat Spülmittel getrunken", modelReply({}));
  const [request] = client.calls;
  assert.equal(request.system[0].cache_control.type, "ephemeral");
  assert.equal(request.messages.at(-1).role, "system");
  assert.match(request.messages.at(-1).content, /01 406 43 43/);
  assert.equal(request.messages[0].content, "Kind hat Spülmittel getrunken");
});

test("unusable model output falls back to the deterministic result", async () => {
  const text = "Kind hat Rohrreiniger getrunken";
  const cases = [
    [modelReply({}, { stop_reason: "refusal" }), "refusal"],
    [modelReply({}, { stop_reason: "max_tokens" }), "truncated"],
    [{ stop_reason: "end_turn", content: [{ type: "text", text: "Call the poison centre." }] }, "invalid_json"],
    [modelReply({ urgency: "harmless" }), "invalid_shape"],
    [modelReply({ reply: "  " }), "invalid_shape"],
    [modelReply({ reply: "Rufen Sie 0800 555 0199 an." }), "unknown_telephone_number"],
    [modelReply({ follow_up_question: "Oder 0800 555 0199?" }), "unknown_telephone_number"],
    [modelReply({ reply: "Rufen Sie {emergency} an." }), "unfilled_placeholder"],
    [new Error("network down"), "no_credentials_or_client_error"],
  ];
  for (const [response, reason] of cases) {
    const { answer, deterministic } = await ask(text, response);
    assert.equal(answer.available, false, reason);
    assert.equal(answer.reason, reason);
    assert.equal(answer.urgency, deterministic.urgency, reason);
    assert.equal(answer.reply, "", reason);
  }
});
