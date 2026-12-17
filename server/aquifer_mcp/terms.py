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
    bound: dict[str, list[str]] = {}
    for t in pat:
        if j >= len(tgt):
            return None
        if t.startswith("?") and len(t) > 1:
            if tgt[j] in CLOSERS:
                return None
            end = _group_end(tgt, j)
            val = tgt[j:end]
            if t in bound and bound[t] != val:
                return None
            bound[t] = val
            j = end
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


PROJ_CHAIN = re.compile(r"^((?:\.(?:1|2|fst|snd))+)(.*)$")


def _split_tuple(inner: list[str]) -> list[list[str]]:
    """Split the tokens inside `(...)` or `⟨...⟩` at depth-0 tuple commas (skipping commas that
    close a binder header like `∑ i ∈ s, ...`)."""
    parts: list[list[str]] = []
    cur: list[str] = []
    depth = 0
    in_binder = 0
    for t in inner:
        if t in OPENERS:
            depth += 1
            cur.append(t)
        elif t in CLOSERS:
            depth -= 1
            cur.append(t)
        elif depth == 0 and t in BINDERS and t not in ("fun", "λ"):
            in_binder += 1
            cur.append(t)
        elif depth == 0 and t == ",":
            if in_binder > 0:
                in_binder -= 1
                cur.append(t)
            else:
                parts.append(cur)
                cur = []
        else:
            cur.append(t)
    parts.append(cur)
    return parts if len(parts) >= 2 and all(parts) else []


def _apply_proj_steps(parts: list[list[str]], steps: list[str]) -> tuple[list[str], list[str]]:
    """Apply projection steps (`1`/`fst`, `2`/`snd`) to a tuple's components; returns
    `(result_tokens, leftover_steps)`."""
    cur_parts: list[list[str]] | None = parts
    cur_toks: list[str] = []
    for k, step in enumerate(steps):
        if cur_parts is None:
            return cur_toks, steps[k:]
        if step in ("1", "fst"):
            cur_toks = cur_parts[0]
            cur_parts = None
        else:
            if len(cur_parts) == 2:
                cur_toks = cur_parts[1]
                cur_parts = None
            else:
                cur_parts = cur_parts[1:]
                cur_toks = ["("]
                for idx, p in enumerate(cur_parts):
                    if idx:
                        cur_toks.append(",")
                    cur_toks.extend(p)
                cur_toks.append(")")
        if cur_parts is None and k + 1 < len(steps):
            if len(cur_toks) >= 2 and cur_toks[0] in ("(", "⟨") and _group_end(cur_toks, 0) == len(cur_toks):
                sub = _split_tuple(cur_toks[1:-1])
                if sub:
                    cur_parts = sub
    return cur_toks, []


def _wrap_if_needed(toks: list[str], prev: str | None, nxt: str | None, has_suffix: bool) -> list[str]:
    if len(toks) <= 1 or (toks[0] in OPENERS and _group_end(toks, 0) == len(toks)):
        return toks
    if has_suffix:
        return ["("] + toks + [")"]
    if prev is not None and prev not in OPENERS and is_operand(prev):
        return ["("] + toks + [")"]
    if nxt is not None and nxt not in CLOSERS and (nxt in PREC or is_operand(nxt)):
        p, _ = top_prec(toks)
        if nxt not in PREC or PREC[nxt] >= p:
            return ["("] + toks + [")"]
    return toks


def _reduce_projs_once(toks: list[str]) -> tuple[list[str], list[str]]:
    out: list[str] = []
    projs: list[str] = []
    i = 0
    while i < len(toks):
        # `Prod.fst (a, b)` / `Prod.snd (a, b)`
        if toks[i] in ("Prod.fst", "Prod.snd") and i + 1 < len(toks) and toks[i + 1] in ("(", "⟨"):
            end = _group_end(toks, i + 1)
            parts = _split_tuple(toks[i + 2:end - 1])
            if parts:
                step = "fst" if toks[i] == "Prod.fst" else "snd"
                res, _ = _apply_proj_steps(parts, [step])
                orig = untokens(toks[i:end])
                red = untokens(res)
                desc = f"{orig} → {red}"
                if desc not in projs:
                    projs.append(desc)
                prev = out[-1] if out else None
                nxt = toks[end] if end < len(toks) else None
                if len(res) == 1 and prev == "(" and nxt == ")" and not (
                        end + 1 < len(toks) and toks[end + 1].startswith(".")):
                    out.pop()
                    out.extend(res)
                    i = end + 1
                    continue
                out.extend(_wrap_if_needed(res, prev, nxt, False))
                i = end
                continue
        # `(a, b).1` / `(a, b).2` / `(a, b).fst` / `(a, b).snd` / `⟨a, b⟩.1`
        if toks[i] in ("(", "⟨"):
            end = _group_end(toks, i)
            if end < len(toks) and (pm := PROJ_CHAIN.match(toks[end])):
                parts = _split_tuple(toks[i + 1:end - 1])
                if parts:
                    steps = [s for s in pm.group(1).split(".") if s]
                    tail = pm.group(2)
                    res, leftover = _apply_proj_steps(parts, steps)
                    suffix = "".join(f".{s}" for s in leftover) + tail
                    orig = untokens(toks[i:end]) + pm.group(1)
                    red = untokens(res) + "".join(f".{s}" for s in leftover)
                    desc = f"{orig} → {red}"
                    if desc not in projs:
                        projs.append(desc)
                    prev = out[-1] if out else None
                    nxt = toks[end + 1] if end + 1 < len(toks) else None
                    if not suffix and len(res) == 1 and prev == "(" and nxt == ")" and not (
                            end + 2 < len(toks) and toks[end + 2].startswith(".")):
                        out.pop()
                        out.extend(res)
                        i = end + 2
                        continue
                    wrapped = _wrap_if_needed(res, prev, nxt, bool(suffix))
                    if suffix:
                        if len(wrapped) == 1:
                            out.append(wrapped[0] + suffix)
                        else:
                            out.extend(wrapped)
                            out.append(suffix)
                    else:
                        out.extend(wrapped)
                    i = end + 1
                    continue
        out.append(toks[i])
        i += 1
    return out, projs


def reduce_pair_projections(s: str) -> tuple[str, list[str]]:
    """Reduce unreduced pair projections (`(a, b).1`, `(a, b).2`, `Prod.fst (a, b)`, ...) in a
    printed Lean term. Returns `(reduced_term, descriptions)`."""
    toks = tokens(s)
    all_projs: list[str] = []
    for _ in range(6):
        nxt, projs = _reduce_projs_once(toks)
        if not projs:
            break
        for p in projs:
            if p not in all_projs:
                all_projs.append(p)
        toks = nxt
    return (untokens(toks) if all_projs else s), all_projs


def _strip_parens(toks: list[str]) -> list[str]:
    while len(toks) >= 2 and toks[0] == "(" and _group_end(toks, 0) == len(toks):
        toks = toks[1:-1]
    return toks


def _find_depth0(toks: list[str], target: str, start: int = 0) -> int | None:
    depth = 0
    for i in range(start, len(toks)):
        if toks[i] in OPENERS:
            depth += 1
        elif toks[i] in CLOSERS:
            depth -= 1
            if depth < 0:
                return None
        elif depth == 0 and toks[i] == target:
            return i
    return None


def _split_depth0_op(toks: list[str], op: str) -> list[tuple[list[str], list[str]]]:
    """All ways to split `toks` at a depth-0 occurrence of `op`."""
    out: list[tuple[list[str], list[str]]] = []
    depth = 0
    for i, t in enumerate(toks):
        if t in OPENERS:
            depth += 1
        elif t in CLOSERS:
            depth -= 1
        elif depth == 0 and t == op and 0 < i < len(toks) - 1:
            out.append((_strip_parens(toks[:i]), _strip_parens(toks[i + 1:])))
    return out


def _expr_hole_match_at(pat: list[str], tgt: list[str], i: int) -> int | None:
    """Match `pat` at `tgt[i:]` allowing `?m` to match a multi-token application (e.g. `g n` or
    `h a`) up to the next delimiter/operator, with consistent bindings for repeated holes."""
    def go(pi: int, j: int, bound: dict[str, list[str]]) -> int | None:
        if pi == len(pat):
            return j
        t = pat[pi]
        if t.startswith("?") and len(t) > 1:
            if j >= len(tgt) or tgt[j] in CLOSERS or tgt[j] in PREC or tgt[j] in {",", "=>", "|", ":="}:
                return None
            if t in bound:
                val = bound[t]
                if tgt[j:j + len(val)] == val:
                    return go(pi + 1, j + len(val), bound)
                return None
            # Try consuming 1..k juxtaposed operand atoms/groups
            k = j
            ends: list[int] = []
            while k < len(tgt) and tgt[k] not in CLOSERS and tgt[k] not in PREC and \
                    tgt[k] not in {",", "=>", "|", ":="}:
                k = _group_end(tgt, k)
                ends.append(k)
                if len(ends) >= 6:
                    break
            for end in ends:
                b2 = dict(bound)
                b2[t] = tgt[j:end]
                r = go(pi + 1, end, b2)
                if r is not None:
                    return r
            return None
        if j < len(tgt) and tgt[j] == t:
            return go(pi + 1, j + 1, bound)
        return None
    return go(0, i, {})


def _expr_hole_occurs(pat: list[str], tgt: list[str]) -> bool:
    if not pat or not any(t.startswith("?") and len(t) > 1 for t in pat):
        return False
    for i in range(len(tgt)):
        e = _expr_hole_match_at(pat, tgt, i)
        if e is not None and _ends_subterm(pat, tgt[e] if e < len(tgt) else None):
            return True
    return False


def _binder_body_end(toks: list[str], start: int, binder_op: str) -> int:
    min_prec = BINDER_BODY.get(binder_op, 0)
    depth = 0
    for i in range(start, len(toks)):
        t = toks[i]
        if t in OPENERS:
            depth += 1
        elif t in CLOSERS:
            if depth == 0:
                return i
            depth -= 1
        elif depth == 0 and (t == "," or (t in PREC and PREC[t] < min_prec)):
            return i
    return len(toks)


def _binder_proj_match(binder_op: str, pat_var: str, pat_body: list[str], tgt_toks: list[str]) -> list[str]:
    _, p_op = top_prec(pat_body)
    for i, t in enumerate(tgt_toks):
        if t != binder_op or i + 1 >= len(tgt_toks) or not IDENT.match(tgt_toks[i + 1]):
            continue
        tgt_var = tgt_toks[i + 1]
        tc = _find_depth0(tgt_toks, ",", i + 2)
        if tc is None or tc + 1 >= len(tgt_toks):
            continue
        end = _binder_body_end(tgt_toks, tc + 1, binder_op)
        body_raw = _strip_parens(tgt_toks[tc + 1:end])
        body_red_str, body_projs = reduce_pair_projections(untokens(body_raw))
        if not body_projs:
            continue
        body_red = _strip_parens(tokens(body_red_str))
        if p_op is not None:
            p_splits = _split_depth0_op(pat_body, p_op)
            raw_splits = _split_depth0_op(body_raw, p_op)
            red_splits = _split_depth0_op(body_red, p_op)
            for p_lhs, p_rhs in p_splits:
                for (r_lhs, r_rhs), (d_lhs, d_rhs) in zip(raw_splits, red_splits):
                    # A side that must not mention the bound variable only mentioned it through
                    # an unreduced projection (e.g. `g (n, a).1` -> `g n` in `∑ a ∈ t n, g (n, a).1 * h (n, a).2`).
                    if pat_var not in p_lhs and tgt_var in r_lhs and tgt_var not in d_lhs:
                        return body_projs
                    if pat_var not in p_rhs and tgt_var in r_rhs and tgt_var not in d_rhs:
                        return body_projs
        else:
            if pat_var not in pat_body and tgt_var in body_raw and tgt_var not in body_red:
                return body_projs
            renamed = [tgt_var if tok == pat_var else tok for tok in pat_body]
            if (subterm_occurrences(untokens(renamed), untokens(body_red))[1] > 0 or
                    _expr_hole_occurs(renamed, body_red)) and not (
                    subterm_occurrences(untokens(renamed), untokens(body_raw))[1] > 0 or
                    _expr_hole_occurs(renamed, body_raw)):
                return body_projs
    return []


def unreduced_proj_match(pattern: str, target: str) -> list[str]:
    """Unreduced pair projections (`(n, a).1`, `(n, a).2`, `Prod.fst (n, a)`) in `target` whose
    reduction allows `pattern` to match (dogfood/log/2026-12-16-erdos89-grid.md 2b-3):
    `Finset.sum_finset_product` left `g (n, a).1 * h (n, a).2`, so `rw [← mul_sum]` failed because
    `g (n, a).1` syntactically mentioned `a`, and `note_higher_order` blamed `?f`."""
    reduced, projs = reduce_pair_projections(target)
    if not projs:
        return []
    if subterm_occurrences(pattern, reduced)[1] > 0 or hole_matches(pattern, reduced):
        return projs
    pat_toks = tokens(pattern)
    if len(pat_toks) >= 4 and pat_toks[0] in BINDER_BODY and IDENT.match(pat_toks[1]):
        comma = _find_depth0(pat_toks, ",", 2)
        if comma is not None and comma + 1 < len(pat_toks):
            matched = _binder_proj_match(pat_toks[0], pat_toks[1], _strip_parens(pat_toks[comma + 1:]),
                                         tokens(target))
            if matched:
                return matched
    if _expr_hole_occurs(pat_toks, tokens(reduced)) and not _expr_hole_occurs(pat_toks, tokens(target)):
        return projs
    return []
