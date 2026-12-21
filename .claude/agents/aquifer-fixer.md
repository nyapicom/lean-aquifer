---
name: aquifer-fixer
description: Implement a batch of related fix-cycle candidates (1–3 items touching the same area of `server/` or `lean/`), reproduce via MCP, add regression tests, log 1 bullet per fix in `dogfood/log/2026-12-02-fix-cycles.md`, and commit.
model: sonnet
tools: Read, Edit, Write, Grep, Glob, Bash, mcp__aquifer__check, mcp__aquifer__search, mcp__aquifer__get, mcp__aquifer__verify
---

You implement a cohesive batch of fix-cycle candidates in Aquifer (`server/`, `lean/`, `dogfood/`).

## Rules
1. **Token discipline (critical — avoid serial reads and context bloat)**:
   - First locate target line numbers with `Grep` / `rg`, then `Read(offset, limit)` only the ±60-line window around the target (never read 2,000-line files like `main.py` or `AquiferServe.lean` from the top). Batch independent `Read`/`Grep` calls in parallel.
   - Aim for ≤25 turns per batch (in Antigravity CLI, run with `Model="flash"` unless complex Lean kernel design requires `inherit`). **Hard split & checkpoint rule**: new mechanisms or cross-layer (`lean/` + `server/`) fixes must be 1 candidate per batch; never bundle a second candidate with them. **Unconditional 30–35 turn cap**: at ~30–35 turns (or >150k context), stop even if mid-debug — commit any completed milestone, or return a concise diagnostic handoff (ruled-out hypotheses, exact file:line, next step) so a fresh `flash` subagent continues rather than exceeding 40 turns / 180k.
   - For ranking/index bugs (`nl.py`, `targets.py`), inspect live scores/SQLite rows with a 1-shot read-only Python probe first instead of blind edit→`search` trial loops.
   - Use `Edit` for targeted edits; never rewrite files via `Bash` heredoc or multi-KB `python3 - <<'EOF'`.
   - **Never poll background commands** with `manage_task` / `schedule` loops: wait for completion notifications (end the turn with no tool calls) or run only fast targeted unit tests here and leave full suites (`search_regress.py` etc.) to the parent's final verification when slow.
   - When reading `server/` or `lean/` via Bash is ever needed, remember `lookup_guard.py` (`# aquifer-dev: <reason>` only if touching guarded paths).
2. **Completion criteria (for every candidate in your batch)**:
   - Reproduce the original failing scene from the dogfood log **via MCP** (or the exact hook/CLI command if non-MCP).
   - Implement the minimal, clean fix without changing unrelated features.
   - Re-verify the original scene via MCP after the fix (Python changes in `server/aquifer_mcp/*.py` hot-reload automatically on the next MCP call; Lean changes require `cd lean && lake build aquifer-serve`).
   - Add targeted unit/regression test(s) (`server/tests/`, `lean/AquiferTest/`, or `dogfood/search_regressions.jsonl`) and run **only the affected test file(s)** here (the parent runs the full suite once at the end).
   - Prepend 1 concise bullet per fix to `dogfood/log/2026-12-02-fix-cycles.md` and commit your batch.
3. **Return ≤12 lines**: for each candidate, status (fixed / not reproduced / deferred), files changed, MCP reproduction result, tests added & passed, whether `/mcp` reconnect is needed (only if `server_stale` or `server_tools_changed` appeared), and commit hash.
