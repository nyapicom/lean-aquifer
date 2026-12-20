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

THEOREM = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?P<mods>(?:(?:private|protected|noncomputable|nonrec)\s+)*)"
                     r"(?:theorem|lemma)\s+(?P<name>[^\s:({\[]+)")
NON_THEOREM = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|scoped|local)\s+)*"
                         r"(?:def|abbrev|instance|structure|inductive|class|axiom)\s+([^\s:({\[]+)")
MACRO_ELAB = re.compile(r"^(?:(?:private|local|scoped)\s+)*(?:macro|elab)\b")
TAINT_TOKENS = frozenset({
    "sorry", "admit", "sorryAx", "native_decide", "bv_decide",
    "ofReduceBool", "trustCompiler", "Lean.ofReduceBool", "Lean.trustCompiler",
})
IDENT_TOK = re.compile(r"(?<![\w.'])([A-Za-z_][\w'.]*)(?![\w'])")
# a line at column 0 that starts the next command (the end of a declaration's text)
NEXT = re.compile(r"^(?:@\[|/--|/-!|private |protected |noncomputable |nonrec |theorem |lemma |def |abbrev |"
                  r"instance |structure |inductive |class |namespace |end\b|section\b|open |variable |"
                  r"universe |set_option |attribute |example |#)")
OPEN = "([{⟨⦃"
LET = re.compile(r"(?:let|have)\s")
IDENT = re.compile(r"[\w.'?!]")
CLOSE = ")]}⟩⦄"


def _strip_comments_and_strings(text: str) -> str:
    """Remove `-- ...`, nested `/- ... -/`, and `"..."` literals so identifier scans ignore comments/strings."""
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            out.append(" ")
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
            out.append(" ")
            continue
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append(" ")
            continue
        out.append(c)
        i += 1
    return "".join(out)


def _decl_end(lines: list[str], start: int) -> int:
    j = start + 1
    while j < len(lines) and not NEXT.match(lines[j]):
        j += 1
    # trailing blank lines and comments belong to what comes next
    while j > start + 1 and (not lines[j - 1].strip() or lines[j - 1].lstrip().startswith("--")):
        j -= 1
    return j


def _token_matches_decl(tok: str, decl_name: str) -> bool:
    if tok == decl_name or tok.endswith("." + decl_name):
        return True
    return "." not in tok and decl_name.endswith("." + tok)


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


def _is_rfl_proof(tail: str) -> bool:
    """True for `rfl` / `by rfl` / short single-line `Eq.refl ...` proofs without `sorry`.

    Replacing `@[simp] lemma ... := rfl` with `sorry` erases Lean's `isRflTheorem` kernel tag,
    causing `dsimp` to skip the lemma in `check(only=...)` while unfolding it in a full `check`.
    """
    cleaned = _strip_comments_and_strings(tail).strip()
    if not cleaned:
        return False
    collapsed = " ".join(cleaned.split())
    if collapsed in ("rfl", "by rfl", "by exact rfl"):
        return True
    if "\n" not in cleaned and len(collapsed) <= 80 and re.fullmatch(
        r"(?:by\s+(?:exact\s+)?)?Eq\.refl\b.*", collapsed
    ):
        return "sorry" not in IDENT_TOK.findall(collapsed)
    return False


def skip_proofs_detailed(
    source: str, only: list[str]
) -> tuple[str, dict[int, str], list[str], list[str], dict[int, str]]:
    """Replace the proofs of the theorems not in `only` (nor same-file `private` lemmas/theorems
    transitively referenced by `only`) by `sorry` (keeping `rfl` proofs intact so `dsimp` behaves
    the same as in a full check).

    Also computes `clean_skipped` (`line -> name` subset of `skipped`): skipped theorems whose
    original text and transitive same-file dependencies contain no `sorry`/`admit`/non-L1 tokens
    or same-file `axiom`s. Returns `(new_source, skipped_by_line, unknown, included_private, clean_skipped)`."""
    lines = source.split("\n")
    wanted = {o.strip() for o in only if o.strip()}
    found: set[str] = set()
    decls: list[tuple[int, int, str, str, bool]] = []  # (start, end, name, kind, is_private)
    macro_tainted = False
    for i, line in enumerate(lines):
        if (m := THEOREM.match(line)):
            name = m.group("name")
            is_priv = "private" in (m.group("mods") or "").split()
            decls.append((i, _decl_end(lines, i), name, "theorem", is_priv))
        elif (m := NON_THEOREM.match(line)):
            name = m.group(1)
            kind = "axiom" if re.search(r"\baxiom\s+" + re.escape(name) + r"\b", line) else "other"
            decls.append((i, _decl_end(lines, i), name, kind, False))
        elif not macro_tainted and MACRO_ELAB.match(line):
            end = _decl_end(lines, i)
            toks = set(IDENT_TOK.findall(_strip_comments_and_strings("\n".join(lines[i:end]))))
            if toks & TAINT_TOKENS:
                macro_tainted = True

    direct_kept: set[int] = set()
    for idx, (_i, _j, name, _kind, _is_priv) in enumerate(decls):
        hit = {w for w in wanted if name == w or name.endswith("." + w) or w.endswith("." + name)}
        if hit:
            found |= hit
            direct_kept.add(idx)

    # Same-file `private` theorems/lemmas (and defs/abbrevs/instances that may call them) indexed
    # by last name component for fast transitive dependency lookup.
    by_tail: dict[str, list[int]] = {}
    all_by_tail: dict[str, list[int]] = {}
    decl_toks: list[set[str]] = []
    tainted: set[int] = set()
    for idx, (i, j, name, kind, is_priv) in enumerate(decls):
        tail_name = name.rsplit(".", 1)[-1]
        all_by_tail.setdefault(tail_name, []).append(idx)
        if (kind == "theorem" and is_priv and idx not in direct_kept) or kind in ("other", "axiom"):
            by_tail.setdefault(tail_name, []).append(idx)
        toks = set(IDENT_TOK.findall(_strip_comments_and_strings("\n".join(lines[i:j]))))
        decl_toks.append(toks)
        if kind == "axiom" or (toks & TAINT_TOKENS):
            tainted.add(idx)

    kept_private: set[int] = set()
    visited = set(direct_kept)
    queue = list(direct_kept)
    while queue:
        cur = queue.pop()
        for tok in decl_toks[cur]:
            for dep in by_tail.get(tok.rsplit(".", 1)[-1], ()):
                if dep >= cur or dep in visited:
                    continue
                if _token_matches_decl(tok, decls[dep][2]):
                    visited.add(dep)
                    queue.append(dep)
                    if decls[dep][3] == "theorem" and decls[dep][4]:
                        kept_private.add(dep)

    # Propagate taint forward from callees to callers so any skipped theorem that transitively
    # depends on a same-file `sorry`/`admit`/axiom/native_decide is NOT treated as clean-skipped.
    if tainted and not macro_tainted:
        dependents: dict[int, list[int]] = {}
        for cur, toks in enumerate(decl_toks):
            for tok in toks:
                for dep in all_by_tail.get(tok.rsplit(".", 1)[-1], ()):
                    if dep != cur and _token_matches_decl(tok, decls[dep][2]):
                        dependents.setdefault(dep, []).append(cur)
        taint_q = list(tainted)
        while taint_q:
            dep = taint_q.pop()
            for cur in dependents.get(dep, ()):
                if cur not in tainted:
                    tainted.add(cur)
                    taint_q.append(cur)

    out = list(lines)
    skipped: dict[int, str] = {}
    clean_skipped: dict[int, str] = {}
    for idx, (i, j, name, kind, _is_priv) in enumerate(decls):
        if kind != "theorem" or idx in direct_kept or idx in kept_private:
            continue
        text = "\n".join(lines[i:j])
        k = proof_start(text)
        if k is None:
            continue
        head, tail = text[:k], text[k:]
        if tail.strip() == "sorry" or tail.strip() == "by sorry" or _is_rfl_proof(tail):
            continue
        new = (head + " sorry" + "\n" * tail.count("\n")).split("\n")
        out[i:j] = new
        skipped[i + 1] = name
        if not macro_tainted and idx not in tainted:
            clean_skipped[i + 1] = name
    included_private = [decls[idx][2] for idx in sorted(kept_private)]
    return "\n".join(out), skipped, sorted(wanted - found), included_private, clean_skipped


def skip_proofs_with_private(source: str, only: list[str]) -> tuple[str, dict[int, str], list[str], list[str]]:
    """Replace the proofs of the theorems not in `only` (nor same-file `private` lemmas/theorems
    transitively referenced by `only`) by `sorry` (keeping `rfl` proofs intact so `dsimp` behaves
    the same as in a full check). A name in `only` matches a declaration written with that name
    or ending in `.name`. Returns `(new_source, skipped_by_line, unknown, included_private)`."""
    new, skipped, unknown, included_private, _ = skip_proofs_detailed(source, only)
    return new, skipped, unknown, included_private


def skip_proofs(source: str, only: list[str]) -> tuple[str, dict[int, str], list[str]]:
    """Replace the proofs of the theorems not in `only` (nor transitively referenced `private`
    lemmas) by `sorry`. Returns `(new_source, skipped_by_line, unknown)`."""
    new, skipped, unknown, _ = skip_proofs_with_private(source, only)
    return new, skipped, unknown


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
