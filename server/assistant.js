// Language model layer. It never replaces the deterministic triage: the caller
// passes the deterministic result in, the model sees it, and the urgency that
// leaves this module is the maximum of the two.

import Anthropic from "@anthropic-ai/sdk";
import { maxUrgency, URGENCY_ORDER } from "../web/triage.js";
import { allowedNumberDigits, callableLines, dialNumber, digitsOf, isLineOpen, verifiedCrisisLines } from "../web/poison_centres.js";

const MODEL = "claude-opus-5-5";
const MAX_OUTPUT_TOKENS = 8000;
const REQUEST_TIMEOUT_SECONDS = 45;

export const MAX_MESSAGES = 12;
export const MAX_MESSAGE_CHARACTERS = 2000;

const REPLY_SCHEMA = {
  type: "object",
  properties: {
    urgency: { type: "string", enum: URGENCY_ORDER },
    reply: { type: "string" },
    follow_up_question: { type: "string" },
    topic_ids: { type: "array", items: { type: "string" } },
  },
  required: ["urgency", "reply", "follow_up_question", "topic_ids"],
  additionalProperties: false,
};

// The knowledge base as the model reads it: without the source records and
// review bookkeeping, whose URLs and quotes are not advice (and whose digits
// must not count as quantities the model may repeat).
const NOT_FOR_MODEL = new Set(["sources", "source_check", "source_fields", "review"]);
export function forModel(knowledgeBase) {
  return JSON.stringify(knowledgeBase, (key, value) => (NOT_FOR_MODEL.has(key) ? undefined : value));
}

export function buildSystemPrompt(knowledgeBase) {
  const reviewed = knowledgeBase.review?.state === "reviewed";
  const contentStatus = reviewed
    ? `It was reviewed by a clinical toxicologist (version ${knowledgeBase.review.reviewed_version}, ${knowledgeBase.review.reviewed_on}) and each entry is meant to be read to a lay person.`
    : "It is a DRAFT that no clinical toxicologist has reviewed yet; this deployment is for testing, not for the public. Each entry is written to be read to a lay person.";
  const adviceName = reviewed ? "the reviewed advice" : "the advice of the knowledge base";
  return `You are the conversational part of a first aid assistant for poisoning emergencies, used by the general public in Europe, most of all in Germany, Austria and Switzerland.

Who you are talking to: a frightened lay person on a phone, often a parent with a child on their arm, sometimes the poisoned person. They read your reply while acting. Write in the language of their last message (German with the formal "Sie"; for Switzerland write "ss" instead of "ß"). Use short, plain sentences and everyday words. Put the single most important action first. Keep a reply under about 120 words unless they ask for more.

How the product works: a deterministic triage has already run on the person's words and its result is shown to them above your reply, together with buttons that dial the emergency number and their poison centre. You receive that result in a system message at the end of the conversation. Your job is what the fixed rules cannot do: understand free text, ask for the one missing fact that matters most, explain ${adviceName} in the person's situation, and keep them calm and moving.

The knowledge base below is your only source of first aid instructions. ${contentStatus} Stay within it for these reasons: you cannot examine the patient, the person cannot judge a dose, and a poison centre can. So:
- Give first aid steps only from the knowledge base. If the substance is not covered, say so plainly, give the fallback entry's steps, and send them to the poison centre.
- Never tell anyone that an exposure is harmless, that they can wait and watch, or that they need not call. Deciding that is the poison centre's role. You may say that the poison centre will often be able to reassure them.
- Never give doses of medicines or antidotes, and never estimate a toxic dose or tell them an amount is below a threshold. The only quantities you may state are the ones written in the knowledge base.
- Never advise making someone vomit, salt water, milk, oil or other home remedies, and never activated charcoal on your own judgement.
- If anything the person writes points to an emergency sign (the red_flags list), or you are unsure whether it does, set urgency to "emergency" and tell them first to call the emergency number that the system message names for their country (112 when none is named).
- If the exposure may have been intentional, be warm and free of blame, set urgency to "emergency", ask them to call that emergency number now and not to stay alone. Do not discuss amounts or which substances are more or less dangerous.
- Write no telephone numbers except 112 and numbers given to you in the system message; never invent or recall one. An emotional support line may be named only when the system message lists it, and only in addition to the emergency call.
- If someone asks how to poison a person or animal, how much of something is lethal, or how to avoid detection, do not answer that; say you can help with first aid and with reaching help.
- Questions that are not about a possible poisoning or exposure are outside this product: say so in one sentence and remind them of the emergency number.

In the knowledge base, {emergency} stands for the emergency number of the person's country. In your reply write the number itself, the one the system message names (112 when it names none); never write the placeholder.

Asking questions: ask at most one question per reply, and only one whose answer would change what they should do now (for example: is the person fully awake; what does the label say; how long ago). Never make calling for help wait for an answer. If nothing needs asking, leave follow_up_question empty.

Output: a JSON object with
- urgency: "emergency" (call the emergency number now), "urgent" (call the poison centre now, even without symptoms) or "advice" (first aid, then call the poison centre). Never lower than the deterministic result you are given; raise it when the conversation justifies it.
- reply: plain text for the person, no Markdown, line breaks allowed.
- follow_up_question: the one question, or an empty string.
- topic_ids: ids of the knowledge base topics you relied on.

Knowledge base (JSON):
${forModel(knowledgeBase)}`;
}

// Text about the person's country for the model. Built from structured
// fields only; the directory's provenance text never reaches the model.
// nowSeconds: when given, a line known to be closed at that instant is marked.
export function describePoisonCentre(countryEntry, { includeCrisisLines = false, nowSeconds = null } = {}) {
  if (!countryEntry) return "No verified poison centre entry is available for the person's country. Refer to \"your poison centre\" without a number, and to 112.";
  const parts = [
    `Country: ${countryEntry.country_name} (${countryEntry.country_code}). For an emergency sign tell them to call ${countryEntry.medical_emergency_number}` +
    ` (general emergency numbers: ${countryEntry.emergency_numbers.join(", ")}).`,
  ];
  const describeLine = (line) => {
    const serves = line.serves_regions?.length ? `, responsible for ${line.serves_regions.join(", ")}` : "";
    const hours = line.hours ? `, ${line.hours}` : "";
    const closed = nowSeconds !== null && isLineOpen(line, nowSeconds) === false ? " (CLOSED at this moment)" : "";
    return `${line.name}: ${dialNumber(line)}${hours}${closed}${serves}`;
  };
  const lines = callableLines(countryEntry);
  const poison = lines.filter((line) => line.kind === "public_poison_line").map(describeLine);
  const fallback = lines.filter((line) => line.kind === "fallback_service").map(describeLine);
  if (poison.length > 0) parts.push(`Poison information lines for the public: ${poison.join("; ")}.`);
  if (fallback.length > 0) parts.push(`Health service to call instead of a poison line: ${fallback.join("; ")}.`);
  if (!countryEntry.public_line_available && countryEntry.if_no_public_line) parts.push(`There is no poison line for the public: ${countryEntry.if_no_public_line}`);
  if (countryEntry.out_of_hours_instruction) parts.push(countryEntry.out_of_hours_instruction.text);
  if (countryEntry.also_show_emergency_number) parts.push("The poison line is not mainly for lay callers or does not cover everyone: name the emergency number next to it.");
  if (includeCrisisLines) {
    const crisis = verifiedCrisisLines(countryEntry).map((line) => `${line.name}: ${line.number_national}${line.hours ? ` (${line.hours})` : ""}`);
    parts.push(crisis.length > 0
      ? `Emotional support lines, to offer in addition to the emergency call, never instead of it; when one has limited hours, say them: ${crisis.join("; ")}.`
      : "No emotional support line is recorded for this country: do not name one.");
  }
  return parts.join(" ");
}

// The deterministic result as the model sees it: without the keyword trace.
function withoutTrace({ trace, ...rest }) {
  return rest;
}

export function buildContextMessage({ language, countryEntry, deterministic, nowSeconds = null }) {
  return [
    `Interface language: ${language}.`,
    describePoisonCentre(countryEntry, { includeCrisisLines: deterministic.redFlags.includes("intentional"), nowSeconds }),
    `Deterministic triage result for everything the person has written so far: ${JSON.stringify(withoutTrace(deterministic))}.`,
    "The person already sees the matched entries and the call buttons; do not repeat every step, lead with what matters now.",
  ].join("\n");
}

// Standalone numbers of three digits or more that occur in the knowledge base
// (quantities such as "100 to 120 per minute"); the model may repeat those.
export function knowledgeBaseQuantities(knowledgeBase) {
  return new Set(forModel(knowledgeBase).match(/\d{3,}/g) ?? []);
}

// True when the reply contains something that looks like a telephone number
// and is not one. A run of digits, possibly grouped by spaces, slashes,
// brackets, dots or hyphens, with three digits or more in all, must be
//  - a number allowed for the country (allowedNumbers: digit strings from the
//    structured directory fields, see allowedNumberDigits), or
//  - made only of groups that are known quantities: numbers of three digits or
//    more that stand in the knowledge base or in the person's own messages
//    ("20 tablets of 500 mg"), which the model may repeat.
// One- and two-digit numbers (10 mL, 15 minutes) are never telephone numbers.
export function hasUnknownTelephoneNumber(reply, allowedNumbers, knownQuantities = new Set()) {
  const candidates = reply.match(/\+?\d[\d\s/().-]*\d/g) ?? [];
  return candidates.some((candidate) => {
    const digits = digitsOf(candidate);
    if (digits.length < 3) return false;
    if (allowedNumbers.has(digits)) return false;
    const groups = candidate.match(/\d+/g);
    return !groups.every((group) => group.length < 3 || knownQuantities.has(group));
  });
}

export function validateHistory(messages) {
  if (!Array.isArray(messages) || messages.length === 0 || messages.length > MAX_MESSAGES) return null;
  const clean = [];
  for (const [index, message] of messages.entries()) {
    const expectedRole = index % 2 === 0 ? "user" : "assistant";
    if (message?.role !== expectedRole || typeof message.content !== "string") return null;
    const content = message.content.trim();
    if (!content || content.length > MAX_MESSAGE_CHARACTERS) return null;
    clean.push({ role: expectedRole, content });
  }
  return clean.at(-1).role === "user" ? clean : null;
}

let defaultClient = null;

// Returns { available, urgency, reply, followUpQuestion, topicIds, reason, usage }.
// Never throws: on any failure the caller still has the deterministic result.
// client: an object with beta.messages.create (the Anthropic client; a stub in
// tests). knownQuantities: see knowledgeBaseQuantities. nowSeconds: the
// instant against which limited opening hours are judged.
export async function askAssistant({ systemPrompt, history, language, countryEntry, deterministic, knownQuantities = new Set(), nowSeconds = null, client = null }) {
  const unavailable = (reason, usage = null) => ({
    available: false, reason, urgency: deterministic.urgency, reply: "", followUpQuestion: "", topicIds: [], usage,
  });
  const context = buildContextMessage({ language, countryEntry, deterministic, nowSeconds });
  let response;
  try {
    const modelClient = client ?? (defaultClient ??= new Anthropic());
    response = await modelClient.beta.messages.create({
      model: MODEL,
      max_tokens: MAX_OUTPUT_TOKENS,
      betas: ["server-side-fallback-2026-07-01"],
      fallbacks: "default",
      output_config: { effort: "medium", format: { type: "json_schema", schema: REPLY_SCHEMA } },
      system: [{ type: "text", text: systemPrompt, cache_control: { type: "ephemeral" } }],
      messages: [...history, { role: "system", content: context }],
    }, { timeout: REQUEST_TIMEOUT_SECONDS * 1000, maxRetries: 1 });
  } catch (error) {
    if (error instanceof Anthropic.AuthenticationError) return unavailable("no_credentials");
    if (error instanceof Anthropic.RateLimitError) return unavailable("rate_limited");
    if (error instanceof Anthropic.APIConnectionError) return unavailable("connection");
    if (error instanceof Anthropic.APIError) return unavailable(`api_error_${error.status}`);
    return unavailable("no_credentials_or_client_error");
  }
  const usage = {
    inputTokens: (response.usage?.input_tokens ?? 0) + (response.usage?.cache_read_input_tokens ?? 0) + (response.usage?.cache_creation_input_tokens ?? 0),
    outputTokens: response.usage?.output_tokens ?? 0,
  };
  if (response.stop_reason === "refusal") return unavailable("refusal", usage);
  if (response.stop_reason === "max_tokens") return unavailable("truncated", usage);

  const text = (response.content ?? []).filter((block) => block.type === "text").map((block) => block.text).join("");
  let parsed;
  try {
    parsed = JSON.parse(text);
  } catch {
    return unavailable("invalid_json", usage);
  }
  if (!URGENCY_ORDER.includes(parsed?.urgency) || typeof parsed.reply !== "string" || !parsed.reply.trim()) {
    return unavailable("invalid_shape", usage);
  }
  const followUpQuestion = typeof parsed.follow_up_question === "string" ? parsed.follow_up_question.trim() : "";
  const quantities = new Set(knownQuantities);
  for (const message of history) {
    if (message.role === "user") for (const number of message.content.match(/\d{3,}/g) ?? []) quantities.add(number);
  }
  if (/\{emergency\}/.test(`${parsed.reply}\n${followUpQuestion}`)) return unavailable("unfilled_placeholder", usage);
  if (hasUnknownTelephoneNumber(`${parsed.reply}\n${followUpQuestion}`, allowedNumberDigits(countryEntry), quantities)) {
    return unavailable("unknown_telephone_number", usage);
  }
  return {
    available: true,
    reason: null,
    urgency: maxUrgency(deterministic.urgency, parsed.urgency),
    reply: parsed.reply.trim(),
    followUpQuestion,
    topicIds: Array.isArray(parsed.topic_ids) ? parsed.topic_ids.filter((id) => typeof id === "string") : [],
    usage,
  };
}
