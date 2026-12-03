"""Collect Mathlib's renames from the deprecated aliases of older Mathlib sources.

Mathlib renames a lemma by keeping the old name as a deprecated alias for some months and then
deleting it. A solver that remembers the old name (`le_or_lt`, `card_insert_of_not_mem`) gets
"Unknown identifier" in the served version, and neither the fuzzy name search nor `did_you_mean`
reaches the new name (dogfood/log/2026-12-03-erdos61-erha89.md friction 5, 8, 10). The aliases
are still in older sources: this reads them and writes one line per old name,

    {"old": "Finset.card_insert_of_not_mem", "new": ["Finset.card_insert_of_notMem",
     "card_insert_of_notMem"], "since": "2025-05-23", "seen": "v4.24.0"}

`new` lists the full names the replacement may resolve to (the namespaces open at the alias, the
longest first); the server keeps those that exist in the served environment and follows the
table again for a replacement that was itself renamed later.

Usage: python3 ingest/mathlib_renames.py OUT.ndjson SRC_ROOT[=VERSION] ...
where each SRC_ROOT contains `Mathlib/` (a Mathlib checkout or an unpacked release tarball).
Later roots win for the same old name. The output is derived data (invariant 5).
"""
from __future__ import annotations

import json
import os
import re
import sys

# `@[deprecated (since := "…")] alias old := new`, `@[simp, deprecated new (since := "…")] theorem old`
ATTR = re.compile(r"@\[([^\]]*\bdeprecated\b[^\]]*)\]")
DEPRECATED = re.compile(r"\bdeprecated\s*(?:([^\s(\]]+)\s*)?(?:\(since\s*:=\s*\"([^\"]*)\"\))?")
DECL = re.compile(r"^\s*(?:(?:private|protected|noncomputable|nonrec|@\[[^\]]*\])\s+)*"
                  r"(alias|theorem|lemma|def|abbrev|instance)\s+([^\s:(⟨\[{]+)(?:\s*:=\s*([^\s]+))?")
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:noncomputable\s+)?section\b")
END = re.compile(r"^\s*end\b\s*(\S*)")


def scan(path: str):
    """Yield (old full name, [new candidates], since) for each deprecated declaration in a file."""
    stack: list[tuple[str, list[str]]] = []  # ("ns" | "sec", components)
    pending: tuple[str | None, str | None] | None = None
    try:
        lines = open(path, encoding="utf-8").read().split("\n")
    except (OSError, UnicodeDecodeError):
        return
    for line in lines:
        if m := NAMESPACE.match(line):
            stack.append(("ns", m.group(1).split(".")))
            continue
        if SECTION.match(line):
            stack.append(("sec", []))
            continue
        if END.match(line) and not line.lstrip().startswith("end_"):
            if stack:
                stack.pop()
            continue
        a = ATTR.search(line)
        if a:
            d = DEPRECATED.search(a.group(1))
            new = d.group(1) if d else None
            if new in ("", "since"):
                new = None
            pending = (new, d.group(2) if d else None)
        if pending is None:
            continue
        rest = line[a.end():] if a else line
        m = DECL.match(rest)
        if not m:
            if rest.strip() and not rest.strip().startswith(("@[", "/--", "--")) and not a:
                pending = None
            continue
        kind, old, target = m.groups()
        new, since = pending
        pending = None
        if kind == "alias":
            new = target or new
        if not new or old.startswith("⟨"):
            continue
        ns = [c for _, cs in stack for c in cs]
        if old.startswith("_root_."):
            full_old = old[len("_root_."):]
        else:
            full_old = ".".join(ns + [old])
        new = new.removeprefix("_root_.")
        # a relative replacement resolves in the open namespaces, innermost first
        cands = [".".join(ns[:i] + [new]) for i in range(len(ns), -1, -1)]
        # a replacement in a sibling namespace of the old name (`Nat.foo` -> `Int.foo` is rare;
        # `protected` names in the same namespace are common) is covered by the first candidate
        yield full_old, list(dict.fromkeys(cands)), since


def collect(roots: list[tuple[str, str]]) -> dict[str, dict]:
    table: dict[str, dict] = {}
    for root, version in roots:
        base = os.path.join(root, "Mathlib")
        for dirpath, _, files in os.walk(base):
            for f in files:
                if f.endswith(".lean"):
                    for old, new, since in scan(os.path.join(dirpath, f)):
                        table[old] = {"old": old, "new": new, "since": since, "seen": version}
    return table


def main(argv: list[str]) -> None:
    out, roots = argv[0], []
    for r in argv[1:]:
        root, _, version = r.partition("=")
        roots.append((root, version or os.path.basename(root.rstrip("/"))))
    table = collect(roots)
    with open(out, "w", encoding="utf-8") as f:
        for old in sorted(table):
            f.write(json.dumps(table[old], ensure_ascii=False) + "\n")
    print(f"{len(table)} renames -> {out}")


if __name__ == "__main__":
    main(sys.argv[1:])
