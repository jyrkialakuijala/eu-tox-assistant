// Request handling of the server, free of I/O at import: createApp receives
// the data and the model function, so that tests can drive it with stubs.
//
// Data policy: the knowledge base and the poison centre directory are read
// once at startup (server.js) and served to browsers from that same copy, so
// the triage in the browser and the deterministic floor in the server always
// use the same data. A change of a data file takes effect at the next restart.
//
// No request content is logged or stored: messages describe health
// emergencies (special category data under GDPR Article 9). The counters hold
// numbers of requests and tokens only.

import { compileKnowledgeBase, triage } from "../web/triage.js";
import { findCountry } from "../web/poison_centres.js";
import { buildSystemPrompt, knowledgeBaseQuantities, validateHistory } from "./assistant.js";

// Leaky bucket: the level drains at drainPerSecond; each request adds 1 and
// is refused when the level would exceed capacity. Idle keys are dropped once
// the map grows past maxKeys.
export function createLeakyBuckets({ capacity, drainPerSecond, maxKeys = 10000 }) {
  const buckets = new Map();
  return {
    allow(key, nowSeconds) {
      const bucket = buckets.get(key) ?? { level: 0, at: nowSeconds };
      bucket.level = Math.max(0, bucket.level - (nowSeconds - bucket.at) * drainPerSecond);
      bucket.at = nowSeconds;
      const allowed = bucket.level + 1 <= capacity;
      if (allowed) bucket.level += 1;
      buckets.set(key, bucket);
      if (buckets.size > maxKeys) {
        for (const [other, value] of buckets) {
          if ((nowSeconds - value.at) * drainPerSecond >= value.level) buckets.delete(other);
        }
      }
      return allowed;
    },
    size: () => buckets.size,
  };
}

// Key under which a client is rate limited. An IPv6 client controls a whole
// /64, so its first four groups are the key; an IPv4 address (also when
// mapped into IPv6) is used whole.
export function rateLimitKey(address) {
  const text = String(address ?? "unknown").trim().toLowerCase();
  const mapped = /^::ffff:(\d+\.\d+\.\d+\.\d+)$/.exec(text);
  if (mapped) return mapped[1];
  if (!text.includes(":")) return text;
  const [head, tail = ""] = text.split("::");
  const headGroups = head ? head.split(":") : [];
  const tailGroups = tail ? tail.split(":") : [];
  const missing = Math.max(0, 8 - headGroups.length - tailGroups.length);
  const groups = text.includes("::") ? [...headGroups, ...Array(missing).fill("0"), ...tailGroups] : headGroups;
  return groups.slice(0, 4).map((group) => group.replace(/^0+(?=.)/, "")).join(":") + "::/64";
}

// The client's address. Behind reverse proxies each hop appends the address
// it saw to X-Forwarded-For; with trustedProxyHops = n the n-th entry from
// the right was written by our own outermost proxy and cannot be forged by
// the client. With 0 the header is ignored.
export function clientAddress({ socketAddress, forwardedFor, trustedProxyHops }) {
  if (trustedProxyHops > 0 && typeof forwardedFor === "string") {
    const entries = forwardedFor.split(",").map((entry) => entry.trim()).filter(Boolean);
    if (entries.length >= trustedProxyHops) return entries[entries.length - trustedProxyHops];
  }
  return socketAddress ?? "unknown";
}

export const DEFAULT_LIMITS = {
  // Per client: a burst of 10 chat requests, then one every 6 s.
  clientBurst: 10,
  clientSecondsPerRequest: 6,
  // Whole service: model calls per hour and per day. Above either, answers are
  // deterministic only. Sized for a pilot; set from the expected run rate.
  assistantCallsPerHour: 600,
  assistantCallsPerDay: 5000,
};

// knowledgeBase, poisonCentres: parsed data files (already validated).
// askAssistant: see assistant.js. now: () => seconds.
export function createApp({ knowledgeBase, poisonCentres, askAssistant, now = () => Date.now() / 1000, limits = DEFAULT_LIMITS }) {
  const compiled = compileKnowledgeBase(knowledgeBase);
  const systemPrompt = buildSystemPrompt(knowledgeBase);
  const knownQuantities = knowledgeBaseQuantities(knowledgeBase);
  const validFlagIds = new Set(knowledgeBase.red_flags.map((flag) => flag.id));
  const validRouteIds = new Set(knowledgeBase.routes.map((route) => route.id));
  const onlyKnown = (list, known) => (Array.isArray(list) ? list.filter((id) => known.has(id)) : []);

  const clientBuckets = createLeakyBuckets({ capacity: limits.clientBurst, drainPerSecond: 1 / limits.clientSecondsPerRequest });
  const hourBucket = createLeakyBuckets({ capacity: limits.assistantCallsPerHour, drainPerSecond: limits.assistantCallsPerHour / 3600 });
  const dayBucket = createLeakyBuckets({ capacity: limits.assistantCallsPerDay, drainPerSecond: limits.assistantCallsPerDay / 86400 });
  const counters = { chatRequests: 0, invalidRequests: 0, assistantCalls: 0, assistantUnavailable: 0, clientLimited: 0, serviceLimited: 0, inputTokens: 0, outputTokens: 0 };

  // body: parsed JSON of POST /api/chat. Returns { status, body }.
  // A rate or budget limit never withholds first aid: the response then
  // carries the deterministic result with assistant_available false.
  async function handleChat(body, address) {
    counters.chatRequests += 1;
    const history = validateHistory(body?.messages);
    if (!history) {
      counters.invalidRequests += 1;
      return { status: 400, body: { error: "invalid_request" } };
    }
    const language = body.language === "de" ? "de" : "en";
    const deterministic = triage(compiled, {
      text: history.filter((message) => message.role === "user").map((message) => message.content).join("\n"),
      checkedRedFlags: onlyKnown(body.checked_red_flags, validFlagIds),
      routes: onlyKnown(body.routes, validRouteIds),
    });
    const countryCode = typeof body.country === "string" ? body.country.toUpperCase() : "";
    const countryEntry = findCountry(poisonCentres, countryCode);
    const deterministicOnly = (reason) => ({
      available: false, reason, urgency: deterministic.urgency, reply: "", followUpQuestion: "", topicIds: [], usage: null,
    });

    const nowSeconds = now();
    let answer;
    if (!clientBuckets.allow(rateLimitKey(address), nowSeconds)) {
      counters.clientLimited += 1;
      answer = deterministicOnly("rate_limited");
    } else if (!hourBucket.allow("service", nowSeconds) || !dayBucket.allow("service", nowSeconds)) {
      counters.serviceLimited += 1;
      answer = deterministicOnly("service_budget");
    } else {
      counters.assistantCalls += 1;
      answer = await askAssistant({ systemPrompt, history, language, countryEntry, deterministic, knownQuantities, nowSeconds });
      if (!answer.available) counters.assistantUnavailable += 1;
      counters.inputTokens += answer.usage?.inputTokens ?? 0;
      counters.outputTokens += answer.usage?.outputTokens ?? 0;
    }
    return {
      status: 200,
      body: {
        urgency: answer.urgency,
        deterministic,
        assistant_available: answer.available,
        unavailable_reason: answer.reason,
        reply: answer.reply,
        follow_up_question: answer.followUpQuestion,
        topic_ids: answer.topicIds,
      },
    };
  }

  return { handleChat, counters, compiled };
}
