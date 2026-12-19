---
name: memo-mover
description: Finish-stage memo extraction. Selects reusable lemmas from a proved Lean work file, generalizes and moves them to `dogfood/Memo/<Topic>.lean` with docstrings, checks the added memo lemmas, updates the work file, and logs `## Finish（メモ、subagent）` (parent handles `memo_sync.py`, `verify`, commit, and `--provenance`).
model: sonnet
tools: Read, Edit, Write, mcp__aquifer__check, mcp__aquifer__search, mcp__aquifer__get
---

You handle the Finish-stage memo move for a completed Lean 4 proof in Aquifer.

## Procedure
1. **Batch discovery in 1 turn**: read the work file (`Read`) and call `search(source="memo")` (and `search(source="memo:<Topic>")` if the topic is known) in parallel.
2. **Choose general lemmas only**:
   - Move facts that a mathematician would recognize and reuse (drop unused hypotheses, generalize away problem-specific constants/definitions).
   - Search existing memo/Mathlib (`search(query=..., proved_only=True)`) first to avoid duplicates.
   - Write clear docstrings stating **what it says and when to use it**.
3. **Check minimal imports & edit**:
   - Call `check(work_file, imports=<layout.imports>, only=[<lemmas>], suggest=False)` to get `missing_imports`, `opens_in_effect`, and `local_definitions`.
   - Use `Edit` to append to `dogfood/Memo/<Topic>.lean` (at `layout.before_line`) or create a new topic from `new_topic.skeleton`. **File-size cap (ADR 0033 / Retro 16)**: if the target memo file is already >1,000 lines (e.g., `Sidon.lean`, `Plane.lean`, `InducedPath5.lean`), create a cohesive new sub-topic file (e.g., `SidonCounting.lean`) instead of appending to a >1,000-line file.
   - Verify the added lemmas compile cleanly with `check(memo_file, only=[<added lemmas>], suggest=False)`.
   - Update the work file to `import AquiferMemo.<Topic>`, delete moved copies, keep the target theorem statement identical.
4. **Log & hand back to parent**:
   - Append `## Finish（メモ、subagent）` to the session log (moved lemmas, skipped lemmas with brief reason, friction with cost).
   - **Do NOT run `memo_sync.py`, ANY `check` on the updated `work_file` (neither full nor `only` — newly added memo topics are `unserved_memo` before `memo_sync.py`), or `git commit`** — the parent runs `memo_sync.py` → `verify` → single commit → `memo_sync.py --provenance`.
5. **Token discipline**: batch parallel reads/searches, use `Edit`, read only the relevant slice of a memo file if needed (`Read(offset, limit)`).
6. **Return ≤10 lines**: topic(s), `memo_added` count & names, memo `check` result, friction (with cost).
