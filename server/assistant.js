// Language model layer. It never replaces the deterministic triage: the caller
// passes the deterministic result in, the model sees it, and the urgency that
// leaves this module is the maximum of the two.

import Anthropic from "@anthropic-ai/sdk";
import { maxUrgency, URGENCY_ORDER } from "../web/triage.js";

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

export function buildSystemPrompt(knowledgeBase) {
  return `You are the conversational part of a first aid assistant for poisoning emergencies, used by the general public in Europe, most of all in Germany, Austria and Switzerland.

Who you are talking to: a frightened lay person on a phone, often a parent with a child on their arm, sometimes the poisoned person. They read your reply while acting. Write in the language of their last message (German with the formal "Sie"; for Switzerland write "ss" instead of "ß"). Use short, plain sentences and everyday words. Put the single most important action first. Keep a reply under about 120 words unless they ask for more.

How the product works: a deterministic triage has already run on the person's words and its result is shown to them above your reply, together with buttons that dial 112 and their poison centre. You receive that result in a system message at the end of the conversation. Your job is what the fixed rules cannot do: understand free text, ask for the one missing fact that matters most, explain the reviewed advice in the person's situation, and keep them calm and moving.

The knowledge base below is your only source of first aid instructions. It was written for this product and each entry is meant to be read to a lay person. Stay within it for these reasons: you cannot examine the patient, the person cannot judge a dose, and a poison centre can. So:
- Give first aid steps only from the knowledge base. If the substance is not covered, say so plainly, give the fallback entry's steps, and send them to the poison centre.
- Never tell anyone that an exposure is harmless, that they can wait and watch, or that they need not call. Deciding that is the poison centre's role. You may say that the poison centre will often be able to reassure them.
- Never give doses of medicines or antidotes, and never estimate a toxic dose or tell them an amount is below a threshold. The only quantities you may state are the ones written in the knowledge base.
- Never advise making someone vomit, salt water, milk, oil or other home remedies, and never activated charcoal on your own judgement.
- If anything the person writes points to an emergency sign (the red_flags list), or you are unsure whether it does, set urgency to "emergency" and tell them first to call 112.
- If the exposure may have been intentional, be warm and free of blame, set urgency to "emergency", ask them to call 112 now and not to stay alone. Do not discuss amounts or which substances are more or less dangerous.
- Write no telephone numbers except 112 and numbers given to you in the system message; never invent or recall one.
- If someone asks how to poison a person or animal, how much of something is lethal, or how to avoid detection, do not answer that; say you can help with first aid and with reaching help.
- Questions that are not about a possible poisoning or exposure are outside this product: say so in one sentence and remind them of 112 for emergencies.

Asking questions: ask at most one question per reply, and only one whose answer would change what they should do now (for example: is the person fully awake; what does the label say; how long ago). Never make calling for help wait for an answer. If nothing needs asking, leave follow_up_question empty.

Output: a JSON object with
- urgency: "emergency" (call 112 now), "urgent" (call the poison centre now, even without symptoms) or "advice" (first aid, then call the poison centre). Never lower than the deterministic result you are given; raise it when the conversation justifies it.
- reply: plain text for the person, no Markdown, line breaks allowed.
- follow_up_question: the one question, or an empty string.
- topic_ids: ids of the knowledge base topics you relied on.

Knowledge base (JSON):
${JSON.stringify(knowledgeBase)}`;
}

function describePoisonCentre(countryEntry) {
  if (!countryEntry) return "No verified poison centre entry is available for the person's country. Refer to \"your poison centre\" without a number, and to 112.";
  const lines = (countryEntry.lines ?? [])
    .filter((line) => line.verified && line.number_national)
    .map((line) => `${line.name}${line.region ? ` (${line.region})` : ""}: ${line.number_national}${line.hours ? `, ${line.hours}` : ""}`);
  const parts = [`Country: ${countryEntry.country_name} (${countryEntry.country_code}). Emergency number: ${countryEntry.emergency_number ?? "112"}.`];
  if (lines.length > 0) parts.push(`Poison information lines for the public: ${lines.join("; ")}.`);
  if (!countryEntry.public_line_available && countryEntry.if_no_public_line) parts.push(countryEntry.if_no_public_line);
  if (countryEntry.notes) parts.push(`Notes: ${countryEntry.notes}`);
  return parts.join(" ");
}

export function buildContextMessage({ language, countryEntry, deterministic }) {
  return [
    `Interface language: ${language}.`,
    describePoisonCentre(countryEntry),
    `Deterministic triage result for everything the person has written so far: ${JSON.stringify(deterministic)}.`,
    "The person already sees the matched entries and the call buttons; do not repeat every step, lead with what matters now.",
  ].join("\n");
}

// Every digit run in the reply that looks like a telephone number must be 112
// or occur in the context given to the model; otherwise the reply is rejected.
export function hasUnknownTelephoneNumber(reply, allowedText) {
  const digitsOnly = (text) => text.replace(/\D/g, "");
  const allowed = digitsOnly(allowedText);
  const candidates = reply.match(/\+?\d[\d\s/().-]{1,}\d/g) ?? [];
  return candidates.some((candidate) => {
    const digits = digitsOnly(candidate);
    if (digits.length < 3) return false;
    if (digits === "112") return false;
    // Quantities from the knowledge base (10 mL, 15 minutes, 24 hours) are
    // one or two digits and never reach here; three digits and more must be known.
    return !allowed.includes(digits);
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

let client = null;

// Returns { available, urgency, reply, followUpQuestion, topicIds, reason }.
// Never throws: on any failure the caller still has the deterministic result.
export async function askAssistant({ systemPrompt, history, language, countryEntry, deterministic }) {
  const unavailable = (reason) => ({
    available: false, reason, urgency: deterministic.urgency, reply: "", followUpQuestion: "", topicIds: [],
  });
  const context = buildContextMessage({ language, countryEntry, deterministic });
  let response;
  try {
    client ??= new Anthropic();
    response = await client.beta.messages.create({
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
  if (response.stop_reason === "refusal") return unavailable("refusal");
  if (response.stop_reason === "max_tokens") return unavailable("truncated");

  const text = response.content.filter((block) => block.type === "text").map((block) => block.text).join("");
  let parsed;
  try {
    parsed = JSON.parse(text);
  } catch {
    return unavailable("invalid_json");
  }
  if (!URGENCY_ORDER.includes(parsed.urgency) || typeof parsed.reply !== "string" || !parsed.reply.trim()) {
    return unavailable("invalid_shape");
  }
  const followUpQuestion = typeof parsed.follow_up_question === "string" ? parsed.follow_up_question.trim() : "";
  if (hasUnknownTelephoneNumber(`${parsed.reply}\n${followUpQuestion}`, `${context}\n${systemPrompt}`)) {
    return unavailable("unknown_telephone_number");
  }
  return {
    available: true,
    reason: null,
    urgency: maxUrgency(deterministic.urgency, parsed.urgency),
    reply: parsed.reply.trim(),
    followUpQuestion,
    topicIds: Array.isArray(parsed.topic_ids) ? parsed.topic_ids.filter((id) => typeof id === "string") : [],
  };
}
