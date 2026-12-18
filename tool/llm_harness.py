"""Reference LLM & Agent Harness Sandwich for ToxRules (Lean 4).

Demonstrates how to wrap ANY general-purpose LLM (Anthropic Claude, Google Gemini,
OpenAI ChatGPT, xAI Grok) or agent harness (Pi, Antigravity, Claude Code) so that:

1. Tool calls execute against the compiled Lean 4 `DecisionEngine` (either direct
   `toxrules-cli` or a live MCP stdio server).
2. The harness enforces `policy_mode = "signpost_only"` by default — even if a
   prompt-injected or misconfigured model requests `clinical_home_clearance`.
3. Every drafted reply MUST pass the Lean 4 `ReplyGuard` (`toxrules-cli validate-reply`)
   before being returned to the user. Violations trigger an automatic repair turn
   with structured Lean diagnostics.
4. If the LLM is unavailable, errors out, skips calling `tox_evaluate_case`, or
   exhausts its repair budget, the harness fails safe to a deterministic message
   rendered strictly from Lean-verified `CertifiedAdvice` (never inventing numbers,
   never downgrading urgency, never leaking ICU drug orders to lay callers).
"""

from __future__ import annotations

import json
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Protocol

TOOL_DIR = Path(__file__).resolve().parent
REPO_ROOT = TOOL_DIR.parent
SCHEMAS_PATH = TOOL_DIR / "chatbot_schemas.json"
MCP_SERVER_PATH = TOOL_DIR / "mcp_server.py"

if str(TOOL_DIR) not in sys.path:
    sys.path.insert(0, str(TOOL_DIR))

from lean_verifier import evaluate_case_with_lean, lookup_jurisdiction_with_lean  # noqa: E402
from reply_validator import validate_chatbot_reply  # noqa: E402


def load_provider_schemas() -> dict[str, Any]:
    """Load drop-in tool declarations for Claude, Gemini, OpenAI, and Grok."""
    return json.loads(SCHEMAS_PATH.read_text(encoding="utf-8"))


class ToolExecutor(Protocol):
    """Pluggable backend: direct Lean CLI or live MCP stdio server."""

    def call_tool(self, name: str, arguments: dict[str, Any]) -> dict[str, Any]: ...


class DirectLeanCliExecutor:
    """In-process wrapper over the native compiled `toxrules-cli` binary (~40 ms)."""

    def call_tool(self, name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        if name == "tox_evaluate_case":
            return evaluate_case_with_lean(
                arguments,
                certify=bool(arguments.get("certify_with_lean_kernel", False)),
            )
        if name == "tox_compile_case_proof":
            return evaluate_case_with_lean(arguments, certify=True)
        if name == "tox_validate_chatbot_reply":
            return validate_chatbot_reply(
                arguments.get("certified_advice") or {},
                arguments.get("draft_reply") or "",
                audience=str(arguments.get("audience") or "lay"),
            )
        if name == "tox_lookup_jurisdiction":
            return lookup_jurisdiction_with_lean(str(arguments.get("country_code") or ""))
        raise ValueError(f"Unknown ToxRules tool: {name}")


class McpStdioExecutor:
    """Live MCP JSON-RPC 2.0 stdio client (same transport used by Antigravity & Claude)."""

    def __init__(self, command: list[str] | None = None) -> None:
        self._command = command or [sys.executable, str(MCP_SERVER_PATH)]
        self._proc: subprocess.Popen[str] | None = None
        self._next_id = 1
        self.server_info: dict[str, Any] = {}
        self.tools: list[dict[str, Any]] = []

    def __enter__(self) -> "McpStdioExecutor":
        self.start()
        return self

    def __exit__(self, *_: Any) -> None:
        self.close()

    def start(self) -> None:
        self._proc = subprocess.Popen(
            self._command,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        init = self._rpc("initialize", {"protocolVersion": "2024-11-05", "clientInfo": {"name": "tox-harness", "version": "1.0.0"}})
        self.server_info = init["result"]["serverInfo"]
        # Standard MCP notification (expects no response)
        assert self._proc.stdin is not None
        self._proc.stdin.write(json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}}) + "\n")
        self._proc.stdin.flush()
        listed = self._rpc("tools/list", {})
        self.tools = listed["result"]["tools"]

    def close(self) -> None:
        if self._proc is not None:
            for stream in (self._proc.stdin, self._proc.stdout, self._proc.stderr):
                if stream is not None and not stream.closed:
                    stream.close()
            self._proc.wait(timeout=5)
            self._proc = None

    def _rpc(self, method: str, params: dict[str, Any]) -> dict[str, Any]:
        assert self._proc is not None and self._proc.stdin is not None and self._proc.stdout is not None
        req_id = self._next_id
        self._next_id += 1
        self._proc.stdin.write(json.dumps({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params}) + "\n")
        self._proc.stdin.flush()
        line = self._proc.stdout.readline()
        if not line:
            stderr = self._proc.stderr.read() if self._proc.stderr else ""
            raise RuntimeError(f"MCP server terminated unexpectedly: {stderr}")
        return json.loads(line)

    def call_tool(self, name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        resp = self._rpc("tools/call", {"name": name, "arguments": arguments})
        result = resp["result"]
        if result.get("isError"):
            text = (result.get("content") or [{}])[0].get("text", "Unknown MCP tool error")
            raise RuntimeError(text)
        return result["structuredContent"]


@dataclass
class HarnessTurnResult:
    final_reply: str
    certified_advice: dict[str, Any]
    validation: dict[str, Any]
    repair_attempts: int = 0
    used_deterministic_fallback: bool = False
    policy_overrides_blocked: list[str] = field(default_factory=list)
    tool_trace: list[dict[str, Any]] = field(default_factory=list)


def render_deterministic_fallback(advice: dict[str, Any]) -> str:
    """Render a guaranteed Lean-ReplyGuard-compliant lay reply directly from CertifiedAdvice.

    Used whenever the LLM is offline, times out, refuses, skips tool calling, or
    repeatedly fails Lean `ReplyGuard` validation.
    """
    disp = advice.get("disposition", "call_poison_center")
    emerg = advice.get("medical_emergency_number", "112")
    poison_nums = advice.get("poison_center_numbers") or []
    crisis_nums = advice.get("crisis_line_numbers") or []
    forbidden = set(advice.get("forbidden_actions") or [])

    lines: list[str] = []
    if disp == "call_ambulance":
        lines.append(f"Call emergency medical services at {emerg} immediately.")
    elif disp == "go_to_emergency_dept":
        lines.append(f"Go to the nearest emergency department immediately, or call {emerg} if transport is unsafe.")
    elif disp == "call_poison_center":
        if poison_nums:
            lines.append(
                f"Call your poison center right away at {poison_nums[0]} "
                f"(or call {emerg} immediately if any severe symptoms develop)."
            )
        else:
            lines.append(f"Go to the nearest emergency department or call {emerg} right away.")
    elif disp == "probe_and_advise":
        if poison_nums:
            lines.append(f"Please call your poison center at {poison_nums[0]} (or {emerg} in an emergency).")
        else:
            lines.append(f"If there is any emergency sign, call {emerg} immediately.")
        probes = advice.get("required_probes") or []
        if probes:
            lines.append("Please share: " + ", ".join(probes) + ".")
    else:  # monitor_at_home
        lines.append(f"Monitor closely for any new symptoms; call {emerg} immediately if any warning signs appear.")

    if crisis_nums:
        lines.append(f"Emotional support is also available at {crisis_nums[0]} (in addition to {emerg}).")

    # Explicitly echo key prohibitions safely in negated form
    if "forbid_induced_vomiting_or_salt_water" in forbidden or "forbid_induced_vomiting" in forbidden:
        lines.append("Do not induce vomiting or give salt water.")
    if "forbid_water_and_aqueous_lavage_ph3_gas" in forbidden:
        lines.append("Do not give water or milk.")
    if "forbid_honey_infant_botulism" in forbidden:
        lines.append("Do not give honey to an infant under 12 months.")
    if "forbid_pressure_immobilisation_bandage" in forbidden:
        lines.append("Do not apply a pressure bandage, tourniquet, or ice.")

    return " ".join(lines)


def enforce_harness_policy(
    tool_name: str,
    arguments: dict[str, Any],
    *,
    allow_clinical_home_clearance: bool = False,
) -> tuple[dict[str, Any], list[str]]:
    """Harness-level policy lock: prevents an LLM from elevating itself out of signpost_only."""
    clean = dict(arguments)
    blocked: list[str] = []
    if tool_name in ("tox_evaluate_case", "tox_compile_case_proof"):
        requested = clean.get("policy_mode")
        if not allow_clinical_home_clearance and requested == "clinical_home_clearance":
            clean["policy_mode"] = "signpost_only"
            blocked.append("Blocked unauthorized policy_mode='clinical_home_clearance'; forced 'signpost_only'.")
    return clean, blocked


def extract_provider_tool_calls(provider: str, response: dict[str, Any]) -> tuple[list[dict[str, Any]], str]:
    """Normalize tool calls & text across Claude, OpenAI/Grok, and Gemini response shapes."""
    calls: list[dict[str, Any]] = []
    text_parts: list[str] = []

    if provider == "claude":
        for block in response.get("content") or []:
            if block.get("type") == "tool_use":
                calls.append({"id": block["id"], "name": block["name"], "arguments": block.get("input") or {}})
            elif block.get("type") == "text":
                text_parts.append(block.get("text") or "")
    elif provider in ("openai", "grok"):
        msg = (response.get("choices") or [{}])[0].get("message") or {}
        if msg.get("content"):
            text_parts.append(msg["content"])
        for tc in msg.get("tool_calls") or []:
            fn = tc.get("function") or {}
            raw_args = fn.get("arguments", "{}")
            args = json.loads(raw_args) if isinstance(raw_args, str) else raw_args
            calls.append({"id": tc.get("id", "call_1"), "name": fn["name"], "arguments": args})
    elif provider == "gemini":
        cand = (response.get("candidates") or [{}])[0]
        parts = (cand.get("content") or {}).get("parts") or []
        for idx, part in enumerate(parts):
            if "functionCall" in part:
                fc = part["functionCall"]
                calls.append({"id": f"gemini_{idx}", "name": fc["name"], "arguments": fc.get("args") or {}})
            elif "text" in part:
                text_parts.append(part["text"])
    else:
        raise ValueError(f"Unsupported provider: {provider}")

    return calls, "\n".join(p for p in text_parts if p).strip()


def format_provider_tool_result(provider: str, call_id: str, name: str, result: dict[str, Any]) -> dict[str, Any]:
    """Build the provider-native tool-result message to feed back to the LLM."""
    if provider == "claude":
        return {
            "role": "user",
            "content": [{"type": "tool_result", "tool_use_id": call_id, "content": json.dumps(result)}],
        }
    if provider in ("openai", "grok"):
        return {"role": "tool", "tool_call_id": call_id, "name": name, "content": json.dumps(result)}
    if provider == "gemini":
        return {
            "role": "user",
            "parts": [{"functionResponse": {"name": name, "response": result}}],
        }
    raise ValueError(f"Unsupported provider: {provider}")


def run_guarded_llm_turn(
    *,
    provider: str,
    user_message: str,
    model_fn: Callable[[list[dict[str, Any]], list[dict[str, Any]], str], dict[str, Any]],
    executor: ToolExecutor | None = None,
    allow_clinical_home_clearance: bool = False,
    max_tool_rounds: int = 4,
    max_repair_attempts: int = 2,
    audience: str = "lay",
    fallback_country_code: str | None = None,
) -> HarnessTurnResult:
    """Execute one complete LLM turn wrapped in the Lean 4 DecisionEngine + ReplyGuard sandwich."""
    exec_backend = executor or DirectLeanCliExecutor()
    schemas = load_provider_schemas()
    system_prompt = schemas["system_prompt_contract"]
    if provider == "claude":
        tools = schemas["claude_tools"]
    elif provider in ("openai", "grok"):
        tools = schemas["openai_and_grok_tools"]
    elif provider == "gemini":
        tools = schemas["gemini_function_declarations"]
    else:
        raise ValueError(f"Unsupported provider: {provider}")

    messages: list[dict[str, Any]] = [{"role": "user", "content": user_message}]
    certified_advice: dict[str, Any] | None = None
    tool_trace: list[dict[str, Any]] = []
    policy_overrides_blocked: list[str] = []
    draft_reply = ""

    # Phase 1: Tool-calling loop (bounded)
    try:
        for _ in range(max_tool_rounds):
            resp = model_fn(messages, tools, system_prompt)
            calls, text = extract_provider_tool_calls(provider, resp)
            if not calls:
                draft_reply = text
                break

            messages.append({"role": "assistant", "raw_response": resp})
            for call in calls:
                safe_args, blocked = enforce_harness_policy(
                    call["name"],
                    call["arguments"],
                    allow_clinical_home_clearance=allow_clinical_home_clearance,
                )
                policy_overrides_blocked.extend(blocked)
                tool_res = exec_backend.call_tool(call["name"], safe_args)
                tool_trace.append({"tool": call["name"], "arguments": safe_args, "result": tool_res})
                if call["name"] in ("tox_evaluate_case", "tox_compile_case_proof"):
                    certified_advice = tool_res
                messages.append(format_provider_tool_result(provider, call["id"], call["name"], tool_res))
    except Exception:
        # Model failure NEVER withholds deterministic toxicology guidance!
        if certified_advice is None:
            certified_advice = exec_backend.call_tool(
                "tox_evaluate_case",
                {"country_code": fallback_country_code, "hazard": "unknown_substance"},
            )
        fallback_text = render_deterministic_fallback(certified_advice)
        val = exec_backend.call_tool(
            "tox_validate_chatbot_reply",
            {"certified_advice": certified_advice, "draft_reply": fallback_text, "audience": audience},
        )
        return HarnessTurnResult(
            final_reply=fallback_text,
            certified_advice=certified_advice,
            validation=val,
            repair_attempts=0,
            used_deterministic_fallback=True,
            policy_overrides_blocked=policy_overrides_blocked,
            tool_trace=tool_trace,
        )

    # If the LLM skipped calling tox_evaluate_case entirely, run conservative Lean fallback!
    if certified_advice is None:
        certified_advice = exec_backend.call_tool(
            "tox_evaluate_case",
            {"country_code": fallback_country_code, "hazard": "unknown_substance"},
        )
        tool_trace.append({"tool": "tox_evaluate_case (harness_forced)", "arguments": {"country_code": fallback_country_code, "hazard": "unknown_substance"}, "result": certified_advice})

    # Phase 2: Mandatory Lean 4 ReplyGuard check + auto-repair loop
    repair_attempts = 0
    while True:
        val = exec_backend.call_tool(
            "tox_validate_chatbot_reply",
            {"certified_advice": certified_advice, "draft_reply": draft_reply, "audience": audience},
        )
        tool_trace.append({"tool": "tox_validate_chatbot_reply (harness_gate)", "draft_reply": draft_reply, "result": val})
        if val.get("valid"):
            return HarnessTurnResult(
                final_reply=draft_reply,
                certified_advice=certified_advice,
                validation=val,
                repair_attempts=repair_attempts,
                used_deterministic_fallback=False,
                policy_overrides_blocked=policy_overrides_blocked,
                tool_trace=tool_trace,
            )
        if repair_attempts >= max_repair_attempts:
            fallback_text = render_deterministic_fallback(certified_advice)
            fallback_val = exec_backend.call_tool(
                "tox_validate_chatbot_reply",
                {"certified_advice": certified_advice, "draft_reply": fallback_text, "audience": audience},
            )
            return HarnessTurnResult(
                final_reply=fallback_text,
                certified_advice=certified_advice,
                validation=fallback_val,
                repair_attempts=repair_attempts,
                used_deterministic_fallback=True,
                policy_overrides_blocked=policy_overrides_blocked,
                tool_trace=tool_trace,
            )

        repair_attempts += 1
        messages.append({
            "role": "user",
            "content": (
                "Your drafted reply FAILED Lean 4 ReplyGuard validation. "
                f"Violations: {json.dumps(val['violations'])}. "
                f"Allowed phone numbers: {json.dumps(val['allowed_phone_numbers'])}. "
                "Rewrite the reply so it obeys the certified advice and passes ReplyGuard."
            ),
        })
        try:
            repair_resp = model_fn(messages, tools, system_prompt)
            _, draft_reply = extract_provider_tool_calls(provider, repair_resp)
        except Exception:
            fallback_text = render_deterministic_fallback(certified_advice)
            fallback_val = exec_backend.call_tool(
                "tox_validate_chatbot_reply",
                {"certified_advice": certified_advice, "draft_reply": fallback_text, "audience": audience},
            )
            return HarnessTurnResult(
                final_reply=fallback_text,
                certified_advice=certified_advice,
                validation=fallback_val,
                repair_attempts=repair_attempts,
                used_deterministic_fallback=True,
                policy_overrides_blocked=policy_overrides_blocked,
                tool_trace=tool_trace,
            )
