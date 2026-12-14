// HTTP server: static files of the web app, the two data files, and the chat
// endpoint. No request content is logged or stored: messages describe health
// emergencies (special category data under GDPR Article 9).

import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { compileKnowledgeBase, triage } from "../web/triage.js";
import { askAssistant, buildSystemPrompt, validateHistory } from "./assistant.js";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const webDirectory = path.join(root, "web");
const dataDirectory = path.join(root, "data");
const port = Number(process.env.PORT ?? 8080);
const host = process.env.HOST ?? "127.0.0.1";

const MAX_BODY_BYTES = 32 * 1024;
const DATA_FILES = new Set(["knowledge_base.json", "poison_centres.json"]);
const CONTENT_TYPES = {
  ".html": "text/html; charset=utf-8",
  ".js": "text/javascript; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".webmanifest": "application/manifest+json; charset=utf-8",
  ".svg": "image/svg+xml",
  ".png": "image/png",
};
const SECURITY_HEADERS = {
  "Content-Security-Policy": "default-src 'self'; img-src 'self' data:; base-uri 'none'; form-action 'none'; frame-ancestors 'none'",
  "X-Content-Type-Options": "nosniff",
  "Referrer-Policy": "no-referrer",
};

const knowledgeBase = JSON.parse(fs.readFileSync(path.join(dataDirectory, "knowledge_base.json"), "utf8"));
const compiled = compileKnowledgeBase(knowledgeBase);
const systemPrompt = buildSystemPrompt(knowledgeBase);

function readPoisonCentres() {
  try {
    return JSON.parse(fs.readFileSync(path.join(dataDirectory, "poison_centres.json"), "utf8"));
  } catch {
    return { countries: [] };
  }
}

// Leaky bucket per client address: the level drains at DRAIN_PER_SECOND and
// each chat request adds 1; a request that would exceed CAPACITY is refused.
const BUCKET_CAPACITY = 10;
const DRAIN_PER_SECOND = 1 / 6;
const buckets = new Map();
function allowRequest(address, nowSeconds) {
  const bucket = buckets.get(address) ?? { level: 0, at: nowSeconds };
  bucket.level = Math.max(0, bucket.level - (nowSeconds - bucket.at) * DRAIN_PER_SECOND);
  bucket.at = nowSeconds;
  const allowed = bucket.level + 1 <= BUCKET_CAPACITY;
  if (allowed) bucket.level += 1;
  buckets.set(address, bucket);
  if (buckets.size > 10000) {
    for (const [key, value] of buckets) {
      if ((nowSeconds - value.at) * DRAIN_PER_SECOND >= value.level) buckets.delete(key);
    }
  }
  return allowed;
}

function send(response, status, headers, body) {
  response.writeHead(status, { ...SECURITY_HEADERS, ...headers });
  response.end(body);
}

function sendJson(response, status, value) {
  send(response, status, { "Content-Type": CONTENT_TYPES[".json"], "Cache-Control": "no-store" }, JSON.stringify(value));
}

function readBody(request) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    request.on("data", (chunk) => {
      size += chunk.length;
      if (size > MAX_BODY_BYTES) {
        reject(new Error("body too large"));
        request.destroy();
        return;
      }
      chunks.push(chunk);
    });
    request.on("end", () => resolve(Buffer.concat(chunks).toString("utf8")));
    request.on("error", reject);
  });
}

async function handleChat(request, response) {
  const address = request.socket.remoteAddress ?? "unknown";
  if (!allowRequest(address, Date.now() / 1000)) {
    sendJson(response, 429, { error: "rate_limited" });
    return;
  }
  let body;
  try {
    body = JSON.parse(await readBody(request));
  } catch {
    sendJson(response, 400, { error: "invalid_request" });
    return;
  }
  const history = validateHistory(body.messages);
  const language = body.language === "de" ? "de" : "en";
  const validFlagIds = new Set(knowledgeBase.red_flags.map((flag) => flag.id));
  const validRouteIds = new Set(knowledgeBase.routes.map((route) => route.id));
  const onlyKnown = (list, known) => (Array.isArray(list) ? list.filter((id) => known.has(id)) : []);
  if (!history) {
    sendJson(response, 400, { error: "invalid_request" });
    return;
  }
  const deterministic = triage(compiled, {
    text: history.filter((message) => message.role === "user").map((message) => message.content).join("\n"),
    checkedRedFlags: onlyKnown(body.checked_red_flags, validFlagIds),
    routes: onlyKnown(body.routes, validRouteIds),
  });
  const countryCode = typeof body.country === "string" ? body.country.toUpperCase() : "";
  const countryEntry = readPoisonCentres().countries.find((country) => country.country_code === countryCode) ?? null;
  const answer = await askAssistant({ systemPrompt, history, language, countryEntry, deterministic });
  sendJson(response, 200, {
    urgency: answer.urgency,
    deterministic,
    assistant_available: answer.available,
    unavailable_reason: answer.reason,
    reply: answer.reply,
    follow_up_question: answer.followUpQuestion,
    topic_ids: answer.topicIds,
  });
}

function serveFile(response, filePath) {
  fs.readFile(filePath, (error, content) => {
    if (error) {
      send(response, 404, { "Content-Type": "text/plain; charset=utf-8" }, "Not found");
      return;
    }
    const type = CONTENT_TYPES[path.extname(filePath)] ?? "application/octet-stream";
    // The service worker and the data files must be revalidated on every load,
    // so that corrected first aid text or telephone numbers reach clients.
    send(response, 200, { "Content-Type": type, "Cache-Control": "no-cache" }, content);
  });
}

const server = http.createServer((request, response) => {
  const url = new URL(request.url ?? "/", "http://localhost");
  if (request.method === "POST" && url.pathname === "/api/chat") {
    handleChat(request, response).catch(() => {
      if (!response.headersSent) sendJson(response, 500, { error: "server_error" });
    });
    return;
  }
  if (request.method !== "GET" && request.method !== "HEAD") {
    send(response, 405, { "Content-Type": "text/plain; charset=utf-8" }, "Method not allowed");
    return;
  }
  if (url.pathname.startsWith("/data/")) {
    const name = url.pathname.slice("/data/".length);
    if (!DATA_FILES.has(name)) {
      send(response, 404, { "Content-Type": "text/plain; charset=utf-8" }, "Not found");
      return;
    }
    serveFile(response, path.join(dataDirectory, name));
    return;
  }
  const relative = url.pathname === "/" ? "index.html" : decodeURIComponent(url.pathname.slice(1));
  const filePath = path.resolve(webDirectory, relative);
  if (!filePath.startsWith(webDirectory + path.sep)) {
    send(response, 404, { "Content-Type": "text/plain; charset=utf-8" }, "Not found");
    return;
  }
  serveFile(response, filePath);
});

server.listen(port, host, () => {
  console.log(`European toxicology assistant listening on http://${host}:${port}`);
});
