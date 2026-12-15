import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { createApp, createLeakyBuckets, rateLimitKey, clientAddress, DEFAULT_LIMITS } from "../server/app.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const readJson = (relative) => JSON.parse(fs.readFileSync(path.join(here, relative), "utf8"));
const knowledgeBase = readJson("../data/knowledge_base.json");
const poisonCentres = readJson("../data/poison_centres.json");

function makeApp({ limits = DEFAULT_LIMITS, answer = null } = {}) {
  const clock = { seconds: 1000 };
  const calls = [];
  const askAssistant = async (request) => {
    calls.push(request);
    return answer ?? {
      available: true, reason: null, urgency: request.deterministic.urgency, reply: "ok", followUpQuestion: "", topicIds: [],
      usage: { inputTokens: 10, outputTokens: 5 },
    };
  };
  const app = createApp({ knowledgeBase, poisonCentres, askAssistant, now: () => clock.seconds, limits });
  return { app, clock, calls };
}

const chat = (text, extra = {}) => ({ messages: [{ role: "user", content: text }], language: "de", country: "de", ...extra });

test("leaky bucket: burst, refusal, drain", () => {
  const buckets = createLeakyBuckets({ capacity: 3, drainPerSecond: 0.5 });
  assert.deepEqual([0, 0, 0, 0].map((time) => buckets.allow("a", time)), [true, true, true, false]);
  assert.equal(buckets.allow("b", 0), true, "keys are independent");
  assert.equal(buckets.allow("a", 1), false, "half a request has drained");
  assert.equal(buckets.allow("a", 2), true);
});

test("rate limit key: IPv4 whole, IPv6 by /64", () => {
  assert.equal(rateLimitKey("203.0.113.7"), "203.0.113.7");
  assert.equal(rateLimitKey("::ffff:203.0.113.7"), "203.0.113.7");
  assert.equal(rateLimitKey("2001:db8:1:2:aaaa:bbbb:cccc:dddd"), rateLimitKey("2001:0db8:0001:0002::1"));
  assert.notEqual(rateLimitKey("2001:db8:1:2::1"), rateLimitKey("2001:db8:1:3::1"));
  assert.equal(rateLimitKey("::1"), "0:0:0:0::/64");
  assert.equal(rateLimitKey(undefined), "unknown");
});

test("client address: the proxy's own X-Forwarded-For entry, not a forged one", () => {
  const socketAddress = "127.0.0.1";
  assert.equal(clientAddress({ socketAddress, forwardedFor: "198.51.100.9", trustedProxyHops: 0 }), "127.0.0.1", "header ignored without a trusted proxy");
  assert.equal(clientAddress({ socketAddress, forwardedFor: "198.51.100.9", trustedProxyHops: 1 }), "198.51.100.9");
  assert.equal(clientAddress({ socketAddress, forwardedFor: "1.2.3.4, 198.51.100.9", trustedProxyHops: 1 }), "198.51.100.9", "a client-supplied entry is to the left");
  assert.equal(clientAddress({ socketAddress, forwardedFor: "1.2.3.4, 198.51.100.9, 10.0.0.2", trustedProxyHops: 2 }), "198.51.100.9");
  assert.equal(clientAddress({ socketAddress, forwardedFor: undefined, trustedProxyHops: 1 }), "127.0.0.1");
});

test("chat: deterministic floor, country entry and counters", async () => {
  const { app, calls } = makeApp();
  const { status, body } = await app.handleChat(chat("Kind hat Rohrreiniger getrunken"), "203.0.113.7");
  assert.equal(status, 200);
  assert.equal(body.urgency, "urgent");
  assert.deepEqual(body.deterministic.topics, ["corrosive"]);
  assert.equal(body.assistant_available, true);
  assert.equal(calls[0].countryEntry.country_code, "DE");
  assert.equal(calls[0].language, "de");
  assert.equal(calls[0].nowSeconds, 1000);
  assert.deepEqual({ ...app.counters }, { chatRequests: 1, invalidRequests: 0, assistantCalls: 1, assistantUnavailable: 0, clientLimited: 0, serviceLimited: 0, inputTokens: 10, outputTokens: 5 });
});

test("chat: unknown red flag and route ids from the client are ignored, known ones count", async () => {
  const { app } = makeApp();
  const { body } = await app.handleChat(chat("Kind hat Spülmittel getrunken", { checked_red_flags: ["bogus", "seizure"], routes: ["eye", "teleport"] }), "a");
  assert.equal(body.urgency, "emergency");
  assert.deepEqual(body.deterministic.redFlags, ["seizure"]);
  assert.deepEqual(body.deterministic.routes, ["swallowed", "eye"]);
});

test("chat: invalid requests are refused without a model call", async () => {
  const { app, calls } = makeApp();
  for (const body of [null, {}, { messages: [] }, { messages: [{ role: "assistant", content: "x" }] }]) {
    assert.equal((await app.handleChat(body, "a")).status, 400);
  }
  assert.equal(calls.length, 0);
  assert.equal(app.counters.invalidRequests, 4);
});

test("chat: a client over its limit still gets first aid, without a model call", async () => {
  const { app, calls, clock } = makeApp();
  for (let i = 0; i < DEFAULT_LIMITS.clientBurst; i += 1) await app.handleChat(chat("Kind hat Rohrreiniger getrunken"), "203.0.113.7");
  const limited = await app.handleChat(chat("Kind hat Rohrreiniger getrunken"), "203.0.113.7");
  assert.equal(limited.status, 200);
  assert.equal(limited.body.assistant_available, false);
  assert.equal(limited.body.unavailable_reason, "rate_limited");
  assert.equal(limited.body.urgency, "urgent");
  assert.equal(calls.length, DEFAULT_LIMITS.clientBurst);
  assert.equal((await app.handleChat(chat("x"), "198.51.100.1")).body.assistant_available, true, "another client is not affected");
  clock.seconds += DEFAULT_LIMITS.clientSecondsPerRequest;
  assert.equal((await app.handleChat(chat("x"), "203.0.113.7")).body.assistant_available, true, "the bucket drains");
});

test("chat: the service budget caps model calls across all clients", async () => {
  const limits = { ...DEFAULT_LIMITS, assistantCallsPerHour: 3, assistantCallsPerDay: 100 };
  const { app, calls } = makeApp({ limits });
  const results = [];
  for (let i = 0; i < 5; i += 1) results.push((await app.handleChat(chat("Kind hat Rohrreiniger getrunken"), `198.51.100.${i}`)).body);
  assert.deepEqual(results.map((body) => body.assistant_available), [true, true, true, false, false]);
  assert.equal(results[4].unavailable_reason, "service_budget");
  assert.equal(results[4].urgency, "urgent");
  assert.equal(calls.length, 3);
  assert.equal(app.counters.serviceLimited, 2);
});

test("chat: an unavailable assistant leaves the deterministic urgency", async () => {
  const answer = { available: false, reason: "refusal", urgency: "advice", reply: "", followUpQuestion: "", topicIds: [], usage: null };
  const { app } = makeApp({ answer });
  const { body } = await app.handleChat(chat("Kind hat Spülmittel getrunken"), "a");
  assert.equal(body.assistant_available, false);
  assert.equal(app.counters.assistantUnavailable, 1);
});
