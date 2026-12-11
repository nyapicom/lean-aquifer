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
LOOKUP_CMDS = {"grep", "rg", "egrep", "find", "sed", "awk", "cat", "head", "tail", "less"}
BYPASS = re.compile(r"#\s*aquifer-(miss|dev):\s*\S")
HEREDOC = re.compile(r"<<-?\s*(['\"]?)(\w+)\1")
# stdout to a file (not `2>`, `>&2`, `>/dev/null`): the command copies, it does not show
TO_FILE = re.compile(r"(?<![0-9&>])>>?\s*(?!&|/dev/null)[^\s|;&]")

MEMO = re.compile(r"dogfood/Memo/[\w./-]*")
# a command that writes a memo file: a redirect or `tee` into it, `sed -i` on it, or a script
# (here-document, `-c`) that opens it for writing. Reading that file back in the same command
# checks the write, it is not a lookup (dogfood/log/2026-12-10-erdos70-erdos-rado.md friction 8,
# 2026-12-11-erdos78-nonconstructive.md friction 8)
MEMO_WRITE = re.compile(
    r"(>>?|\btee\s+(-a\s+)?)\s*\S*dogfood/Memo/"
    r"|\bsed\s+-i\b[^|;&\n]*dogfood/Memo/"
    r"|\.write_text\(|\.write\(|open\([^)]*,\s*['\"][wa]")

MESSAGE = (
    "Blocked by dogfood/lookup_guard.py (ADR 0028): look this up with Aquifer "
    "(search query=/name=/module=/source=, get, check's did_you_mean). "
    "If Aquifer cannot answer, retry with a comment `# aquifer-miss: <the failed call>` "
    "and log it as friction with its cost. Developing Aquifer itself: `# aquifer-dev: <reason>`."
)


MEMO_EDIT = (
    " Reading a memo file to move lemmas into it or edit it: use the Read tool on that file (allowed), "
    "or search(source=\"memo:<Topic>\") for its `file` and `layout` (imports, where to append)."
)


def memo_only(cmd: str) -> bool:
    """The command reads memo files and nothing else that is guarded (dogfood/log/2026-12-11-erdos80-books.md,
    Finish: two blocked reads before the Read tool)."""
    cmd = strip_heredocs(cmd)
    return bool(MEMO.search(cmd)) and not GUARDED.search(MEMO.sub("", cmd))


def strip_heredocs(cmd: str) -> str:
    """Drop the bodies of here-documents: text appended to a log is not a lookup."""
    out, end = [], None
    for line in cmd.split("\n"):
        if end is not None:
            if line.strip() == end:
                end = None
            continue
        out.append(line)
        m = HEREDOC.search(line)
        if m:
            end = m.group(2)
    return "\n".join(out)


def writes_memo(cmd: str) -> bool:
    """The command writes a memo file (the path is named and some write to it appears)."""
    return bool(MEMO.search(cmd) and MEMO_WRITE.search(cmd))


def is_lookup(cmd: str) -> bool:
    """A lookup command (grep, sed, cat, ...) that reads the served sources or the memo and shows
    what it read. Not: `git add dogfood/Memo/...`, a commit message or a here-document that
    mentions those paths, a copy of a memo file to another file (`cat … > out`, `sed … > out`,
    `sed -i`) (dogfood/log/2026-12-03-erdos61-bnss23.md friction 14, 16), reading back the memo
    files that the same command writes. `cd` into a guarded directory makes the later lookups of
    the command guarded."""
    own = writes_memo(cmd)
    cmd = strip_heredocs(cmd)
    inside = False
    for pipeline in re.split(r"\n|;|&&|\|\|", cmd):
        copies = bool(TO_FILE.search(pipeline))
        for stage in pipeline.split("|"):
            words = [w for w in stage.split() if not re.fullmatch(r"\w+=\S*", w)]
            if not words:
                continue
            name = words[0].rsplit("/", 1)[-1].strip("(`")
            if name == "cd":
                inside = bool(GUARDED.search(stage))
                continue
            if name == "xargs" and len(words) > 1:
                name = words[1].rsplit("/", 1)[-1]
            if name not in LOOKUP_CMDS or copies or (name == "sed" and "-i" in words):
                continue
            if own and not inside and MEMO.search(stage) and not GUARDED.search(MEMO.sub("", stage)):
                continue  # reads back the memo it writes
            if inside or GUARDED.search(stage) or (name == "xargs" and GUARDED.search(pipeline)):
                return True
    return False


def main() -> None:
    data = json.load(sys.stdin)
    tool = data.get("tool_name")
    inp = data.get("tool_input") or {}
    if tool == "Bash":
        cmd = inp.get("command", "")
        blocked = is_lookup(cmd) and not BYPASS.search(cmd)
    elif tool == "Read":
        path = inp.get("file_path", "")
        blocked = bool(re.search(r"\.lake/packages|ingest/work/served", path))
    else:
        blocked = False
    if blocked:
        print(json.dumps({"hookSpecificOutput": {
            "hookEventName": "PreToolUse",
            "permissionDecision": "deny",
            "permissionDecisionReason": MESSAGE + (MEMO_EDIT if tool == "Bash" and memo_only(cmd) else ""),
        }}))


if __name__ == "__main__":
    main()
