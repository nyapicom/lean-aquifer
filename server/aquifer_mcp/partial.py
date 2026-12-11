"""`check(only=...)`: elaborate the proofs of some declarations of a long file and take the other
theorems' statements on trust.

A 2100-line work file went over the 60 s limit of one request, and the subagents copied lemmas to
a scratch file (with `sorry` stand-ins for what they used) or ran `lake env lean` for three minutes
(dogfood/log/2026-12-03-erdos61-bnss23.md friction 11, 13). Here the proof of every `theorem` /
`lemma` not named is replaced by `sorry` before elaborating. Definitions, instances and
structures are kept whole (their values matter). Line numbers do not change: the removed text's
line breaks are kept.
"""
import re

THEOREM = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                     r"(?:theorem|lemma)\s+([^\s:({\[]+)")
# a line at column 0 that starts the next command (the end of a declaration's text)
NEXT = re.compile(r"^(?:@\[|/--|/-!|private |protected |noncomputable |nonrec |theorem |lemma |def |abbrev |"
                  r"instance |structure |inductive |class |namespace |end\b|section\b|open |variable |"
                  r"universe |set_option |attribute |example |#)")
OPEN = "([{⟨⦃"
LET = re.compile(r"(?:let|have)\s")
IDENT = re.compile(r"[\w.'?!]")
CLOSE = ")]}⟩⦄"


def proof_start(text: str) -> int | None:
    """The index just after the first `:=` at bracket depth 0 outside comments and strings, or
    None (a declaration by pattern matching, `| 0 => ...`, has none and is kept whole)."""
    depth, i, n, lets = 0, 0, len(text), 0
    while i < n:
        c = text[i]
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith("/-", i):
            level, i = 1, i + 2
            while i < n and level:
                if text.startswith("/-", i):
                    level, i = level + 1, i + 2
                elif text.startswith("-/", i):
                    level, i = level - 1, i + 2
                else:
                    i += 1
            continue
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            continue
        if c == "\n" and depth == 0 and text[i + 1:].lstrip(" \t").startswith("|"):
            # the arms of a definition by pattern matching come before any `:=` of the
            # declaration itself; a `have h := …` inside an arm is not a proof start (Erdős 65
            # friction 56: "rcases failed: `x✝ : ?m` is not an inductive datatype")
            return None
        if depth == 0 and LET.match(text, i) and (i == 0 or not IDENT.match(text[i - 1])):
            # `let b : ℝ := …` in the statement: its `:=` is not the proof's (Erdős 81 Work 1)
            lets += 1
            i += 3
            continue
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and text.startswith(":=", i):
            if not lets:
                return i + 2
            lets -= 1
            i += 2
            continue
        i += 1
    return None


def skip_proofs(source: str, only: list[str]) -> tuple[str, dict[int, str], list[str]]:
    """Replace the proofs of the theorems not in `only` by `sorry`. A name in `only` matches a
    declaration written with that name or ending in `.name`. Returns the new source, the skipped
    declarations by line (1-based), and the names of `only` that match no theorem."""
    lines = source.split("\n")
    wanted = {o.strip() for o in only if o.strip()}
    found: set[str] = set()
    starts = [(i, m.group(1)) for i, line in enumerate(lines) if (m := THEOREM.match(line))]
    out = list(lines)
    skipped: dict[int, str] = {}
    for i, name in starts:
        hit = {w for w in wanted if name == w or name.endswith("." + w) or w.endswith("." + name)}
        if hit:
            found |= hit
            continue
        j = i + 1
        while j < len(lines) and not NEXT.match(lines[j]):
            j += 1
        # trailing blank lines and comments belong to what comes next
        while j > i + 1 and (not lines[j - 1].strip() or lines[j - 1].lstrip().startswith("--")):
            j -= 1
        text = "\n".join(lines[i:j])
        k = proof_start(text)
        if k is None:
            continue
        head, tail = text[:k], text[k:]
        if tail.strip() == "sorry" or tail.strip() == "by sorry":
            continue
        new = (head + " sorry" + "\n" * tail.count("\n")).split("\n")
        out[i:j] = new
        skipped[i + 1] = name
    return "\n".join(out), skipped, sorted(wanted - found)


def drop_skipped(r: dict, skipped: dict[int, str], sent: str | None = None) -> None:
    """Remove what the replaced proofs add to a `check` result: their "declaration uses `sorry`"
    warnings, their declarations (all use `sorryAx` now) and their open goals. A goal is reported
    at the `sorry`, which is on a later line than the name when the statement spans lines: those
    goals got suggestions and `related_by_meaning` (Erdős 65 friction 20)."""
    if not skipped:
        return
    lines = set(skipped)
    goal_lines = set(lines)
    if sent is not None:
        text = sent.split("\n")
        for start in skipped:
            for k in range(start - 1, len(text)):
                if text[k].rstrip().endswith("sorry"):
                    goal_lines.add(k + 1)
                    break
    names = set(skipped.values())

    def mine(n: str) -> bool:
        return any(n == s or n.endswith("." + s) for s in names)

    if isinstance(r.get("messages"), list):
        r["messages"] = [m for m in r["messages"] if not (
            m.get("line") in lines and m.get("severity") == "warning"
            and m.get("text", "").strip() == "declaration uses `sorry`")]
    if isinstance(r.get("decls"), list):
        r["decls"] = [d for d in r["decls"] if not mine(d.get("name", ""))]
    for key in ("open_goals", "suggestions"):
        if isinstance(r.get(key), list):
            r[key] = [g for g in r[key] if not (isinstance(g, dict) and g.get("line") in goal_lines)]
