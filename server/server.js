// Entry point: reads and validates the data files, then serves the static web
// app, the two data files and POST /api/chat. Request handling is in app.js.
//
// Deployment: the server binds to 127.0.0.1 and is meant to run behind a
// reverse proxy that terminates TLS and appends the client address to
// X-Forwarded-For. Set TRUSTED_PROXY_HOPS to the number of your own proxies in
// front of it (1 for a single proxy); with 0 the header is ignored and the
// socket address is used, which is right only without a proxy.
//
// Environment: PORT (8080), HOST (127.0.0.1), TRUSTED_PROXY_HOPS (0),
// ASSISTANT_CALLS_PER_HOUR (600), ASSISTANT_CALLS_PER_DAY (5000),
// ALLOW_DRAFT_CONTENT (unset: refuse to start while the knowledge base is a
// draft), MAX_DIRECTORY_AGE_DAYS (183: warn when the directory is older).

import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { validateDirectory, directoryAgeDays } from "../web/poison_centres.js";
import { askAssistant } from "./assistant.js";
import { createApp, clientAddress, DEFAULT_LIMITS } from "./app.js";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const webDirectory = path.join(root, "web");
const dataDirectory = path.join(root, "data");
const port = Number(process.env.PORT ?? 8080);
const host = process.env.HOST ?? "127.0.0.1";
const trustedProxyHops = Number(process.env.TRUSTED_PROXY_HOPS ?? 0);
const maxDirectoryAgeDays = Number(process.env.MAX_DIRECTORY_AGE_DAYS ?? 183);

const MAX_BODY_BYTES = 32 * 1024;
const COUNTER_LOG_SECONDS = 3600;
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

function fail(message) {
  console.error(`Refusing to start: ${message}`);
  process.exit(1);
}

// Both data files are read once; a broken file stops the server here instead
// of degrading silently later.
function loadData(name) {
  const raw = fs.readFileSync(path.join(dataDirectory, name));
  try {
    return { raw, parsed: JSON.parse(raw.toString("utf8")) };
  } catch (error) {
    return fail(`${name} is not valid JSON (${error.message})`);
  }
}

const knowledgeBaseFile = loadData("knowledge_base.json");
const poisonCentresFile = loadData("poison_centres.json");
const knowledgeBase = knowledgeBaseFile.parsed;
const poisonCentres = poisonCentresFile.parsed;

const directoryErrors = validateDirectory(poisonCentres);
if (directoryErrors.length > 0) fail(`poison_centres.json is inconsistent:\n  ${directoryErrors.join("\n  ")}`);
if (directoryAgeDays(poisonCentres, Date.now() / 1000) > maxDirectoryAgeDays) {
  console.warn(`Warning: telephone numbers were last verified on ${poisonCentres.verified_on}, more than ${maxDirectoryAgeDays} days ago.`);
}
if (knowledgeBase.review?.state !== "reviewed") {
  if (process.env.ALLOW_DRAFT_CONTENT !== "1") {
    fail("the first aid knowledge base is a draft that no clinical toxicologist has reviewed. Set ALLOW_DRAFT_CONTENT=1 to run it for testing; do not expose it to the public.");
  }
  console.warn("Warning: serving DRAFT first aid content (ALLOW_DRAFT_CONTENT=1). Not for the public.");
}

const DATA_FILES = new Map([
  ["knowledge_base.json", knowledgeBaseFile.raw],
  ["poison_centres.json", poisonCentresFile.raw],
]);

const app = createApp({
  knowledgeBase,
  poisonCentres,
  askAssistant,
  limits: {
    ...DEFAULT_LIMITS,
    assistantCallsPerHour: Number(process.env.ASSISTANT_CALLS_PER_HOUR ?? DEFAULT_LIMITS.assistantCallsPerHour),
    assistantCallsPerDay: Number(process.env.ASSISTANT_CALLS_PER_DAY ?? DEFAULT_LIMITS.assistantCallsPerDay),
  },
});

function send(response, status, headers, body) {
  response.writeHead(status, { ...SECURITY_HEADERS, ...headers });
  response.end(body);
}

function sendJson(response, status, value) {
  send(response, status, { "Content-Type": CONTENT_TYPES[".json"], "Cache-Control": "no-store" }, JSON.stringify(value));
}

function notFound(response) {
  send(response, 404, { "Content-Type": "text/plain; charset=utf-8" }, "Not found");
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

async function handleChatRequest(request, response) {
  let body;
  try {
    body = JSON.parse(await readBody(request));
  } catch {
    sendJson(response, 400, { error: "invalid_request" });
    return;
  }
  const address = clientAddress({
    socketAddress: request.socket.remoteAddress,
    forwardedFor: request.headers["x-forwarded-for"],
    trustedProxyHops,
  });
  const result = await app.handleChat(body, address);
  sendJson(response, result.status, result.body);
}

function serveFile(response, filePath) {
  fs.readFile(filePath, (error, content) => {
    if (error) {
      notFound(response);
      return;
    }
    const type = CONTENT_TYPES[path.extname(filePath)] ?? "application/octet-stream";
    // Revalidated on every load, so that a corrected app reaches clients.
    send(response, 200, { "Content-Type": type, "Cache-Control": "no-cache" }, content);
  });
}

const server = http.createServer((request, response) => {
  const url = new URL(request.url ?? "/", "http://localhost");
  if (request.method === "POST" && url.pathname === "/api/chat") {
    handleChatRequest(request, response).catch(() => {
      if (!response.headersSent) sendJson(response, 500, { error: "server_error" });
    });
    return;
  }
  if (request.method !== "GET" && request.method !== "HEAD") {
    send(response, 405, { "Content-Type": "text/plain; charset=utf-8" }, "Method not allowed");
    return;
  }
  if (url.pathname.startsWith("/data/")) {
    const content = DATA_FILES.get(url.pathname.slice("/data/".length));
    if (!content) {
      notFound(response);
      return;
    }
    send(response, 200, { "Content-Type": CONTENT_TYPES[".json"], "Cache-Control": "no-cache" }, content);
    return;
  }
  let relative;
  try {
    relative = url.pathname === "/" ? "index.html" : decodeURIComponent(url.pathname.slice(1));
  } catch {
    notFound(response);
    return;
  }
  const filePath = path.resolve(webDirectory, relative);
  if (!filePath.startsWith(webDirectory + path.sep)) {
    notFound(response);
    return;
  }
  serveFile(response, filePath);
});

// Anonymous run-rate counters, once an hour: numbers only, no request content.
setInterval(() => {
  console.log(`counters ${new Date().toISOString()} ${JSON.stringify(app.counters)}`);
}, COUNTER_LOG_SECONDS * 1000).unref();

server.listen(port, host, () => {
  console.log(`European toxicology assistant listening on http://${host}:${port}`);
});
