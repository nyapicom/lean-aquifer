"""Reading printed Lean terms token by token: what a type mismatch or a failed `rw` leaves to guess.

- Two types that print the same up to the names of bound variables (`fun ψ => …` and
  `fun i => …`) differ in hidden arguments: Lean showed only the binder names, and the cause was a
  `Decidable` instance (dogfood/log/2026-12-03-erdos61-bnss23.md friction 4, 8).
- A `rw` pattern found in the printed target is not necessarily a subterm: `c * #B` in
  `2 * c * #B` (that is `(2 * c) * #B`), `l` in `lam` (friction 3, 12). The note that the two
  differ in hidden arguments was then wrong.
"""
import re

TOKEN = re.compile(r"\s+|[()\[\]{}⟨⟩⦃⦄,]|[^\s()\[\]{}⟨⟩⦃⦄,]+")
IDENT = re.compile(r"^[^\W\d][\w'!?✝₀-₉ₐ-ₜ.]*$")
BINDERS = {"fun", "λ", "∀", "∃", "∃!", "∑", "∏", "⋃", "⋂", "Σ", "Π", "⨆", "⨅", "∫"}
OPENERS = {"(", "[", "{", "⟨", "⦃"}
CLOSERS = {")", "]", "}", "⟩", "⦄"}
# Lean 4 / Mathlib notation precedences of common infix operators
PREC = {"^": 75, "*": 70, "/": 70, "%": 70, "•": 73, "∘": 90, "+": 65, "-": 65, "∪": 65, "∩": 70,
        "\\": 70, "++": 65, "=": 50, "≠": 50, "<": 50, ">": 50, "≤": 50, "≥": 50, "∣": 50, "∈": 50,
        "∉": 50, "⊆": 50, "⊂": 50, "≡": 50, "∧": 35, "∨": 30, "→": 25, "↔": 20}
RIGHT = {"^", "∧", "∨", "→", "∘"}
ATOM, APP = 10_000, 1_024


def tokens(s: str) -> list[str]:
    return [t for t in TOKEN.findall(s) if not t.isspace()]


def alpha_norm(s: str) -> list[str]:
    """The tokens of `s` with bound variable names replaced by their order of binding."""
    toks = tokens(s)
    out = list(toks)
    rename: dict[str, str] = {}
    k = 0
    for i, t in enumerate(toks):
        names = []
        if t in BINDERS:
            j = i + 1
            while j < len(toks) and (IDENT.match(toks[j]) or toks[j] in OPENERS):
                if IDENT.match(toks[j]):
                    names.append(j)
                j += 1
        elif t == "{" and i + 2 < len(toks) and IDENT.match(toks[i + 1]) and toks[i + 2] in ("|", "∈", ":"):
            names.append(i + 1)
        for j in names:
            rename[toks[j]] = f"·{k}"
            k += 1
        if t in rename and IDENT.match(t):
            out[i] = rename[t]
    return out


def same_up_to_binders(a: str, b: str) -> bool:
    return tokens(a) != tokens(b) and alpha_norm(a) == alpha_norm(b)


def top_prec(pat: list[str]) -> tuple[int, str | None]:
    """The precedence of the loosest operator at bracket depth 0 of a pattern (ATOM for one token,
    APP for an application), and that operator."""
    depth, best, op = 0, None, None
    for t in pat:
        if t in OPENERS:
            depth += 1
        elif t in CLOSERS:
            depth -= 1
        elif depth == 0 and t in PREC and (best is None or PREC[t] < best):
            best, op = PREC[t], t
    if best is not None:
        return best, op
    return (ATOM, None) if len(pat) == 1 else (APP, None)


def is_operand(t: str | None) -> bool:
    """A token that ends (or starts) an operand: an identifier, a literal, a bracket."""
    return t is not None and t not in PREC and t not in {",", ":", "=>", "↦", "|", ":="} and \
        t not in BINDERS


def subterm_occurrences(pattern: str, target: str) -> tuple[int, int]:
    """(occurrences of the pattern's tokens in the target, those that are subterms by the
    precedences of the operators around them)."""
    pat, tgt = tokens(pattern), tokens(target)
    if not pat:
        return 0, 0
    p, op = top_prec(pat)
    right_assoc = op in RIGHT
    found = sub = 0
    for i in range(len(tgt) - len(pat) + 1):
        if tgt[i:i + len(pat)] != pat:
            continue
        found += 1
        left = tgt[i - 1] if i > 0 else None
        right = tgt[i + len(pat)] if i + len(pat) < len(tgt) else None
        ok = True
        if p == ATOM:
            ok = left != "."
        elif p == APP:
            # `g f x` is `(g f) x`: `f x` is not a subterm; `f x y` is `(f x) y`: it is
            ok = not (left is not None and left not in OPENERS and is_operand(left))
        else:
            if left in PREC and (PREC[left] > p or (PREC[left] == p and not right_assoc)):
                ok = False
            if left is not None and left not in OPENERS and is_operand(left):
                ok = False  # an application `f a + b` is `(f a) + b`
            if right in PREC and (PREC[right] > p or (PREC[right] == p and right_assoc)):
                ok = False
            if right is not None and right not in CLOSERS and is_operand(right):
                ok = False
        sub += ok
    return found, sub


def untokens(toks: list[str]) -> str:
    out = ""
    for k, t in enumerate(toks):
        prev = toks[k - 1] if k else None
        if prev is not None and not (prev in OPENERS or t in CLOSERS or t == "," or prev in ("#", "↑")):
            out += " "
        out += t
    return out


def _group_end(toks: list[str], i: int) -> int:
    """The index after the token or bracketed group starting at `i`."""
    if toks[i] not in OPENERS:
        return i + 1
    depth = 0
    for j in range(i, len(toks)):
        depth += toks[j] in OPENERS
        depth -= toks[j] in CLOSERS
        if depth == 0:
            return j + 1
    return len(toks)


def _match_holes(pat: list[str], tgt: list[str], i: int) -> int | None:
    """The end of a match of `pat` at `tgt[i:]`, a `?m` of the pattern standing for one token or
    bracketed group of the target; None if it does not match."""
    j = i
    for t in pat:
        if j >= len(tgt):
            return None
        if t.startswith("?") and len(t) > 1:
            if tgt[j] in CLOSERS:
                return None
            j = _group_end(tgt, j)
        elif tgt[j] == t:
            j += 1
        else:
            return None
    return j


def hole_matches(pattern: str, target: str) -> list[str]:
    """Subterms of the target the pattern matches as printed when its metavariables (`?f`,
    `?m.49`) stand for any argument: a `rw [← wsum_split …]` printed `?f fun i => …` where the
    target had `f fun i => …`, and failed on a hidden instance
    (dogfood/log/2026-12-11-erdos82-upper.md friction 8)."""
    pat, tgt = tokens(pattern), tokens(target)
    if not any(t.startswith("?") and len(t) > 1 for t in pat):
        return []
    out = []
    for i in range(len(tgt)):
        e = _match_holes(pat, tgt, i)
        if e is not None and _ends_subterm(pat, tgt[e] if e < len(tgt) else None):
            out.append(untokens(tgt[i:e]))
    return out


# a big operator's body (`∑ i ∈ s, body`) is parsed at precedence 67, a `fun`'s as far as it goes
BINDER_BODY = {"∑": 67, "∏": 67, "fun": 0, "λ": 0}


def _ends_subterm(pat: list[str], right: str | None) -> bool:
    """Whether a match of `pat` followed by the token `right` is a whole subterm: `∑ i ∈ s, ?h (i+1)`
    matched `∑ i ∈ s, g (i+1)` inside `∑ i ∈ s, g (i+1) * 2` (82 friction 4)."""
    if right is None or right in CLOSERS or right == ",":
        return True
    body = BINDER_BODY.get(pat[0])
    if body is not None:
        return right in PREC and PREC[right] < body
    p, op = top_prec(pat)
    if p >= APP:
        return right in PREC or right in {"=>", "|", ":="}
    return right in PREC and (PREC[right] < p or (PREC[right] == p and op not in RIGHT))


HO_HOLE = re.compile(r"(\?[\w.']+)\s+(?=[(\w↑#])")


def higher_order_holes(pattern: str) -> list[str]:
    """Metavariables applied to arguments in a printed pattern (`?h (i + 1)`): `rw` cannot guess
    the function, so a lemma `∀ h, … h (x i) …` given `_` fails to match
    (dogfood/log/2026-12-11-erdos82-upper.md friction 4)."""
    out: list[str] = []
    for m in HO_HOLE.finditer(pattern):
        rest = pattern[m.end():]
        if rest[:1] and not re.match(r"(?:=>|:=|\||then|else)\b", rest) and m.group(1) not in out:
            out.append(m.group(1))
    return out


def same_head(pattern: str, target: str, limit: int = 3) -> list[str]:
    """Subterms of the target with the pattern's head (`#`, `Finset.card`, `∑`) and as many
    arguments, other than the pattern: where its arguments came from elsewhere, e.g. an implicit
    `s` inferred from `fun C hC => (mem_filter.1 hC).2` (2026-12-16-erdos83-ak.md friction 7)."""
    pat, tgt = tokens(pattern), tokens(target)
    if len(pat) < 2 or pat[0] in OPENERS or pat[0] in CLOSERS or pat[0] in PREC or pat[0].startswith("?"):
        return []
    nargs, k = 0, 1
    while k < len(pat):
        if pat[k] in PREC or pat[k] in {",", "=>", "|"}:
            return []  # not a plain application
        k = _group_end(pat, k)
        nargs += 1
    out: list[str] = []
    for i, t in enumerate(tgt):
        if t != pat[0]:
            continue
        j, n = i + 1, 0
        while n < nargs and j < len(tgt) and tgt[j] not in CLOSERS and tgt[j] not in PREC:
            j, n = _group_end(tgt, j), n + 1
        s = untokens(tgt[i:j])
        if n == nargs and tgt[i:j] != pat and s not in out:
            out.append(s)
    return out[:limit]
