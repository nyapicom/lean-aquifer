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
