# Integrating ToxRules (Lean 4) into LLMs & Agent Harnesses

This directory contains tested, drop-in configuration templates showing how to
connect the Lean 4 `DecisionEngine` + `ReplyGuard` (`toxrules-cli` / MCP v0.4.0)
to **Antigravity**, **Pi**, **Claude**, **Gemini**, **ChatGPT**, and **Grok**.

## 1. Antigravity (MCP + Skill + Lifecycle Hooks)

- **MCP server:** Merge [`mcp_config.json`](mcp_config.json) into `~/.gemini/config/mcp_config.json` (or a plugin's `mcp_config.json`).
- **Skill (progressive disclosure):** Copy [`SKILL.md`](SKILL.md) to `.agents/skills/toxrules/SKILL.md`.
- **Lifecycle hooks (policy lock + ReplyGuard auto-repair):** Copy [`hooks.json`](hooks.json) to `.agents/hooks.json`.
  - `PreToolUse` runs [`../hooks/agy_tox_guard_hook.py`](../hooks/agy_tox_guard_hook.py) and denies unauthorized `clinical_home_clearance` calls or malformed ISO codes.
  - `PostInvocation` checks the drafted reply against Lean 4 `ReplyGuard` and returns `terminationBehavior: "force_continue"` with a repair `systemMessage` if any violation is detected.

## 2. Claude (Claude Code / Claude Desktop / Anthropic Messages API)

- **Claude Code / Claude Desktop (MCP):** Copy [`mcp_config.json`](mcp_config.json) to `.mcp.json` (Claude Code) or merge into `claude_desktop_config.json` (Claude Desktop).
- **Claude Code Skill:** Copy [`SKILL.md`](SKILL.md) to `.claude/skills/toxrules/SKILL.md`.
- **Anthropic Messages API (`tool_use`):** Load `claude_tools` and `system_prompt_contract` from [`../chatbot_schemas.json`](../chatbot_schemas.json) and wrap your model loop with [`../llm_harness.py`](../llm_harness.py).

## 3. Pi Agent Harness (CLI + Extension)

- **Zero-daemon CLI extension:** Copy [`pi_toxrules_extension.ts`](pi_toxrules_extension.ts) into `.pi/extensions/toxrules.ts` (or `~/.pi/agent/extensions/toxrules.ts`). It invokes `lean/.lake/build/bin/toxrules-cli` directly over `stdio` (~40 ms per call) and locks `policy_mode` in `pi.on("tool_call", ...)`.
- **Skill:** Copy [`SKILL.md`](SKILL.md) to `~/.pi/agent/skills/toxrules/SKILL.md`.

## 4. Gemini, OpenAI ChatGPT & xAI Grok

- Use `gemini_function_declarations` or `openai_and_grok_tools` from [`../chatbot_schemas.json`](../chatbot_schemas.json) with the sandwich loop in [`../llm_harness.py`](../llm_harness.py) (`run_guarded_llm_turn`).

## Running the Harness Integration Tests

```sh
python3 -m unittest tests/test_harness_integrations.py -v
```
