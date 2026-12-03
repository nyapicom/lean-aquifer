#!/usr/bin/env python3
"""PreToolUse hook: lookups go through Aquifer, not grep (ADR 0028).

Blocks Bash lookups (grep, rg, find, sed, awk, cat, head, tail, less) over the
served sources (Mathlib, the corpora) and the memo files, and Read of the served
sources. A command carrying `# aquifer-miss: <the Aquifer call that failed>` (proof
work) or `# aquifer-dev: <reason>` (developing Aquifer itself) passes; each such
bypass is friction to log with its cost.
"""
import json
import re
import sys

GUARDED = re.compile(r"\.lake/packages|ingest/work/served|dogfood/Memo|/mathlib/|Mathlib/[A-Z]")
LOOKUP = re.compile(r"(^|[|;&(`\s])(grep|rg|egrep|find|sed|awk|cat|head|tail|less)\s")
BYPASS = re.compile(r"#\s*aquifer-(miss|dev):\s*\S")

MESSAGE = (
    "Blocked by dogfood/lookup_guard.py (ADR 0028): look this up with Aquifer "
    "(search query=/name=/module=/source=, get, check's did_you_mean). "
    "If Aquifer cannot answer, retry with a comment `# aquifer-miss: <the failed call>` "
    "and log it as friction with its cost. Developing Aquifer itself: `# aquifer-dev: <reason>`."
)


def main() -> None:
    data = json.load(sys.stdin)
    tool = data.get("tool_name")
    inp = data.get("tool_input") or {}
    if tool == "Bash":
        cmd = inp.get("command", "")
        blocked = bool(GUARDED.search(cmd) and LOOKUP.search(cmd) and not BYPASS.search(cmd))
    elif tool == "Read":
        path = inp.get("file_path", "")
        blocked = bool(re.search(r"\.lake/packages|ingest/work/served", path))
    else:
        blocked = False
    if blocked:
        print(json.dumps({"hookSpecificOutput": {
            "hookEventName": "PreToolUse",
            "permissionDecision": "deny",
            "permissionDecisionReason": MESSAGE,
        }}))


if __name__ == "__main__":
    main()
