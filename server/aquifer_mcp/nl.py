"""Natural-language search over the served statements (ADR 0014).

Each statement is indexed by words, not by the shape of its type: its name split into words, its
docstring, the docstrings of the constants it mentions (corpus definitions in full, Mathlib's
first paragraph), its module's docstrings (the problem text in Compfiles, the reference in
formal-conjectures) and its type as text. With `AQUIFER_NL_MATHLIB=on`, Mathlib's theorems and
definitions too: by docstring and name, and every theorem by the tokens of its type in reading
order (`typeTokens` in `AquiferServe.lean`), so that a formula in the query matches (ADR 0023). A solver whose proof uses its own definitions can
describe what it needs in words ("product of homogeneous polynomials in two variables") and
still reach a stored result stated with other definitions.

Ranking is BM25 (SQLite FTS5, English stemming), with per-field weights. No model, network or
cost; embeddings or AI-written summaries can be added later without changing the tool.
"""
import asyncio
import functools
import hashlib
import json
import math
import os
import re
import sqlite3
import threading
import unicodedata

from . import memo
from .lexical import terms

# bm25 weights for: words, summary, uses (use-case queries and usual names), doc, dep_docs, module_doc, type
WEIGHTS = (3.0, 5.0, 5.0, 4.0, 1.5, 1.0, 0.5)
# competition names and problem numbers, removed from the descriptions of a hidden problem
COMPETITION = re.compile(r"\b(IMO|USAMO|USA(?:MO)?|olympiads?|competitions?|(?:19|20)\d\d\s+Problem\s+\d+|"
                         r"Problem\s+\d+)\b", re.I)
RRF_K = 20
# how deep each ranking is read before fusion; not below `limit` * 4, and not less for a small
# `limit`: with 50, `Walk.isPath_append` was 9th of 20 but missing from a top 10 (Erdős 65 friction 26)
DEPTH = 80
WORD_WEIGHT = 1.0
FORMULA_BOOST = 1.0
SYM_WEIGHT = 1.0
# the solver's own memo (ADR 0016: own reuse first): its best word matches get a second
# rank-fusion term, so that a memo entry is not buried under Mathlib results with shorter
# docstrings (dogfooding 2026-12-02). Only the top MEMO_DEPTH memo matches count, and only those
# already in the word ranking: a memo entry that matches one incidental word of the query (a
# variable name such as `Q` in a goal) is not raised (dogfooding 2026-12-02, Erdős 16). The memo
# ranking matches the entry's own text only (`MEMO_COLUMNS`), not its module's header or the
# docstrings it uses: every entry of a memo file shares the header ("Erdős 30 ...,
# dogfood/...lean"), so a query naming another Erdős problem raised unrelated memo entries
# (`max_sub_sq_le_of_le` for a covering-congruence goal; search regression, 2026-12-02).
MEMO_WEIGHT = 2.0
# memo entries among this many best word matches can be raised: with Mathlib's undocumented
# lemmas indexed, `exists_plane_coords` fell to 67th behind `Orthonormal.*` (Q-NL-1, ADR 0023)
MEMO_POOL = 200
MEMO_DEPTH = 3
MEMO_COLUMNS = "{words summary uses doc type}"
# and only an entry whose own text matches at least `MEMO_MIN_TERMS` distinct words,
# `MEMO_MIN_COV` of the query's IDF weight, and `MEMO_MIN_REL_COV` of the best match's
# coverage: entries matching only generic terms ("finite", "set", "prime", "factors") must not
# displace theorems that cover much more of the query, while synonyms/phrasing differences
# ("orthonormal basis" vs "unit vector orthogonal") keep `rel_cov` near 1.0
MEMO_MIN_TERMS = 2
MEMO_MIN_COV = 0.25
MEMO_MIN_REL_COV = 0.70
# adjacent word pairs of the query found adjacent in a document: usual names are phrases
# ("incenter-excenter lemma", "angle bisector", "sum of two squares")
PHRASE_WEIGHT = 1.0
# the phrase ranking counts only among the best word matches (Q-NL-1, ADR 0023)
PHRASE_AMONG = 50
# Mathlib's undocumented theorems also get a ranking of their own by the words of their name (with
# `NAME_GLOSS`): in the word ranking their name is in the type column at weight 0.5, under every
# docstring that shares a word ("concatenation of two paths is a path" found topological `Path`s,
# not `Walk.isPath_append`; Erdős 65 friction 26, 67). A separate ranking keeps their 230k names
# out of the word ranking, where they pushed out the memo entries (search regression). At 1.0 two
# regression cases at ranks 7 and 9 dropped out of their top 10.
NAME_WEIGHT = 0.75
STOP = set("a an and are as at be by for from has have in into is it its of on or that the then "
           "there these this to was where which with whose show prove proof lemma theorem result "
           "statement every all any some".split())


def name_words(name: str) -> str:
    parts = re.split(r"[._'«»]+", name)
    words = []
    for p in parts:
        # camelCase / PascalCase / digits
        ws = re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+|\d+", p)
        words += ws
        # a one-letter prefix is also kept joined to its word (`setLIntegral` -> "l integral" and
        # "lintegral"; the one-letter word is dropped from queries, dogfood/log/
        # 2026-12-03-erdos50-singular.md friction 6)
        words += [a + b for a, b in zip(ws, ws[1:]) if len(a) == 1 and a.isupper() and b[:1].isupper()]
    return " ".join(w.lower() for w in words)


# English for the abbreviations of Mathlib's naming convention, added to the words of a name: a
# terse docstring does not say what the name says (dogfooding 2026-12-02, Erdős 30:
# `sq_sum_le_card_mul_sum_sq` was not found by "the square of a sum is at most the number of terms
# times the sum of squares", whose words are in the name only as `sq`, `le`, `card`, `mul`).
NAME_GLOSS = {
    "le": "at most less or equal", "lt": "less than smaller", "ge": "at least greater or equal",
    "gt": "greater than larger", "sq": "square", "sqrt": "square root", "pow": "power",
    "zpow": "integer power", "mul": "product times multiplication", "add": "sum plus addition",
    "sub": "difference minus subtraction", "div": "quotient division", "neg": "negation minus",
    "inv": "inverse reciprocal", "lintegral": "lebesgue integral", "card": "cardinality number of elements size count",
    "ncard": "cardinality number of elements size count", "dvd": "divides divisor divisibility",
    "abs": "absolute value", "nonneg": "nonnegative", "pos": "positive", "ne": "not equal distinct",
    "eq": "equal", "iff": "if and only if equivalent", "mem": "membership element belongs",
    "comm": "commutative", "assoc": "associative", "succ": "successor", "pred": "predecessor",
    "gcd": "greatest common divisor", "lcm": "least common multiple", "deriv": "derivative",
    "tsum": "infinite sum series", "smul": "scalar multiplication", "nsmul": "multiple",
    "finset": "finite set", "nat": "natural number", "int": "integer", "rat": "rational",
    "dist": "distance", "norm": "norm length", "inj": "injective", "surj": "surjective",
    # graph walks and asymptotics (Erdős 65 friction 26, 67: "concatenation of two paths is a
    # path" found topological `Path`s, not `Walk.isPath_append`; "log is little o of a power"
    # found nothing of `isLittleO_log_rpow_atTop`)
    "append": "concatenation concatenate join", "concat": "concatenation append",
    "adj": "adjacent neighbor edge", "rpow": "real power exponent",
    # `Sym2.card_subtype_not_diag` was not found by "number of off-diagonal elements of Sym2"
    # (dogfood/log/2026-12-11-erdos79-minimal.md friction 6)
    "diag": "diagonal", "sym2": "unordered pairs edges", "powerset": "subsets",
    # `Measure.addHaar_closedBall` was not found by "volume of closed ball ... radius to the
    # dimension" (dogfood/log/2026-12-16-erdos90-lattice.md Plan friction 2);
    # `Nat.padicValNat_def` for p-adic valuation (dogfood/log/2026-12-16-erdos89-grid.md 1-2)
    "haar": "volume", "finrank": "dimension", "padic": "adic valuation",
}
# glosses of word pairs of a name (`atTop` is "at top")
PAIR_GLOSS = {"at top": "infinity tends large", "little o": "negligible asymptotically smaller",
              "big o": "asymptotically bounded", "is path": "path simple no repeated vertices",
              "is cycle": "cycle closed", "not diag": "off diagonal distinct pairs",
              "off diag": "off diagonal distinct pairs"}


def name_gloss(words: str) -> str:
    """English for the Mathlib abbreviations among the words of a name (`NAME_GLOSS`)."""
    ws = words.split()
    pairs = (PAIR_GLOSS.get(f"{a} {b}") for a, b in zip(ws, ws[1:]))
    return " ".join(dict.fromkeys([NAME_GLOSS[w] for w in ws if w in NAME_GLOSS] + [p for p in pairs if p]))


# Docstrings write `ε`, `δ`, `μ`; queries say "epsilon", "delta" (dogfood/log/
# 2026-12-03-erdos50-singular.md friction 6: "… (epsilon delta)" missed a docstring "in terms
# of `ε` and `δ`"). Both sides spell the letters out.
GREEK = dict(zip("αβγδεζηθικλμνξπρστυφχψωΓΔΘΛΞΠΣΦΨΩϵϕ", (
    "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma tau "
    "upsilon phi chi psi omega gamma delta theta lambda xi pi sigma phi psi omega epsilon phi").split()))
GREEK_RE = re.compile("[" + "".join(GREEK) + "]")


def spell_greek(text: str) -> str:
    return GREEK_RE.sub(lambda m: f" {GREEK[m.group()]} ", text)


def fold(text: str) -> str:
    """Lower case without diacritics, as the index tokenizer (`remove_diacritics 2`) stores words:
    "Füredi", "Erdős", "Lindström" are matched as "furedi", "erdos", "lindstrom" (dogfooding
    2026-12-02, Erdős 30 `obryant`: "Füredi" was split into "f" and "redi" and found nothing)."""
    return "".join(c for c in unicodedata.normalize("NFKD", text.lower()) if not unicodedata.combining(c))


def strip_diacritics(text: str) -> str:
    return "".join(c for c in unicodedata.normalize("NFKD", text) if not unicodedata.combining(c))


def fts_query(text: str) -> str:
    # Split camelCase identifiers (`padicValNat` → `padicvalnat`, `padic`, `val`, `nat`) so queries
    # naming Lean constants match `name_words` in `nl` and `nm` as well as literal docstrings.
    words: list[str] = []
    for raw in re.findall(r"[A-Za-z]+|\d+", strip_diacritics(spell_greek(text))):
        low = raw.lower()
        if low not in STOP and len(low) > 1:
            words.append(low)
        parts = re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+", raw)
        if len(parts) > 1:
            parts += [a + b for a, b in zip(parts, parts[1:])
                      if len(a) == 1 and a.isupper() and b[:1].isupper()]
            for p in parts:
                pl = p.lower()
                if pl not in STOP and len(pl) > 1:
                    words.append(pl)
    return " OR ".join(f'"{w}"' for w in dict.fromkeys(words))


def phrase_query(text: str) -> str:
    """FTS5 phrases of the adjacent content words of the query (separated by spaces or hyphens
    or dashes only, so that a pair does not cross a comma or a stop word; "Cauchy–Schwarz" with
    an en dash is the pair "cauchy schwarz" like "Cauchy-Schwarz")."""
    text = fold(spell_greek(text))
    toks = list(re.finditer(r"[A-Za-z]+|\d+", text))
    pairs = []
    for a, b in zip(toks, toks[1:]):
        if re.fullmatch(r"[\s\-\u2010-\u2015]+", text[a.end():b.start()]) and \
                all(t.group() not in STOP and len(t.group()) > 1 for t in (a, b)):
            pairs.append(f'"{a.group()} {b.group()}"')
    return " OR ".join(dict.fromkeys(pairs))


def snippet(doc: dict, n: int = 200) -> str:
    for k in ("summary", "doc", "module_doc"):
        t = " ".join((doc.get(k) or "").split())
        if t:
            return t if len(t) <= n else t[:n] + " …"
    return ""


def hide_denied(docs: list[dict], denied: set[str]) -> list[dict]:
    """Benchmarks (ADR 0011): statements of a denied source keep their own text but lose
    everything that names the problem: the module docstring (problem text), the module part of the
    name (e.g. "usa 2022 p 1") in the word and symbol rankings, and the source IDs."""
    out = []
    for d in docs:
        if denied and set(d.get("sources") or []) & denied:
            prefix, _, short = d["name"].partition(".")
            # the names of the module's own definitions in the type name the problem as well
            ty = (d.get("type") or "").replace(prefix + ".", "")
            d = dict(d, module_doc="", sources=[], words=name_words(short), sym_name=short, type=ty,
                     hidden_problem=True)
        out.append(d)
    return out


def is_alias(d: dict) -> bool:
    """Mathlib's alias declarations (docstring "**Alias** of `X`."): the docstring says nothing
    but the target's name, and being short it outranks real results (dogfooding 2026-12-02:
    "set up coordinates" returned `Set.up_*`). The target is indexed with its own docstring."""
    return (d.get("doc") or "").lstrip().startswith("**Alias**")


# the words of the notation in the tokens of a type (`typeTokens` prints notation as its symbol)
SYMBOL_WORDS = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "mod", "^": "pow", "≤": "le",
                "<": "lt", "≥": "ge", ">": "gt", "∣": "dvd", "∑": "sum", "∏": "prod", "∑'": "tsum",
                "#": "card", "√": "sqrt", "|": "abs", "⁻¹": "inv", "∈": "mem"}


def const_words(tokens: str) -> str:
    """The words of the constant names and notation among the tokens of a type (`typeTokens`),
    without repeats and without bound variables (`Nat.primeFactors n * m` → "prime factors mul")."""
    words = (name_words(t.rsplit(".", 1)[-1]) if "." in t else SYMBOL_WORDS.get(t, "")
             for t in tokens.split())
    return " ".join(dict.fromkeys(w for ws in words for w in ws.split()))


# brackets and separators: the tokens of a type (`typeTokens`) have none, and a printed type has
# them where a query need not
SYM_SKIP = set(terms("( ) [ ] { } , : . ⦃ ⦄ ⟨ ⟩").split())


def formula_share(text: str) -> float:
    """The share of a query's tokens (without brackets and separators) that are not English words
    of three letters or more: symbols, numbers, variables. "sum over range of differences
    f (i + 1) - f i" is about half a formula."""
    toks = [t for t in re.findall(r"[^\W_]+|[^\w\s]", fold(text)) if terms(t) not in SYM_SKIP]
    if not toks:
        return 0.0
    return sum(not (t.isalpha() and t.isascii() and (len(t) >= 3 or t in STOP)) for t in toks) / len(toks)


def sym_terms(text: str) -> str:
    """The symbol-ranking tokens of a text: its identifiers, numbers and symbols (`terms`)
    without brackets and separators, and each adjacent pair of them as one more token, so that a
    formula in a query matches the same formula in a type ("f (i + 1) - f i" has "+ 1", "- f"),
    not every type with the same symbols somewhere (Q-NL-1, ADR 0023)."""
    toks = [t for t in terms(text).split() if t not in SYM_SKIP]
    return " ".join(toks + [f"p{a}{b}" for a, b in zip(toks, toks[1:])])


def mathlib_doc(d: dict) -> dict:
    """A Mathlib declaration (`mathlib_doc_page`) as a search document: its docstring, the words
    and symbols of its type for the symbol ranking (`sym_type`), and for a theorem without a
    docstring the words of the constants in its type (`type_words`; Q-NL-1, ADR 0023). Its type
    is printed only when it is shown (`decl_brief`): printing all of Mathlib takes too long."""
    theorem = d.get("kind") == "theorem"
    extra = {}
    cw = const_words(d.get("tokens") or "")
    if not d.get("doc"):
        # the name goes with the type, at the type's low weight: 230k undocumented names in the
        # word column pushed the memo entries out of the word ranking (search regression)
        name = name_words(d["name"])
        words = f"{name} {cw}".strip()
        extra = {"words": "", "type_words": f"{words} {name_gloss(words)}".strip()}
    return {"name": d["name"], "module": d.get("module"), "corpus": "mathlib",
            "role": "mathlib_theorem" if theorem else "mathlib_definition",
            # checked when shown (`decl_brief`); a definition is never "proved"
            "status": "proved" if theorem else "definition", "doc": d.get("doc") or "", "type": "",
            "sym_type": d.get("tokens") or ""} | extra


_STEM_LOCK = threading.Lock()
_STEM_CONN: sqlite3.Connection | None = None


@functools.lru_cache(maxsize=4096)
def _fts_stems(word: str) -> tuple[str, ...]:
    """Tokenize and stem one query word with the same FTS5 tokenizer as `nl`."""
    global _STEM_CONN
    with _STEM_LOCK:
        if _STEM_CONN is None:
            _STEM_CONN = sqlite3.connect(":memory:", check_same_thread=False)
            _STEM_CONN.execute("CREATE VIRTUAL TABLE s USING fts5(x, tokenize='porter unicode61 remove_diacritics 2')")
            _STEM_CONN.execute("CREATE VIRTUAL TABLE sv USING fts5vocab(s, row)")
        _STEM_CONN.execute("DELETE FROM s")
        _STEM_CONN.execute("INSERT INTO s VALUES (?)", (word,))
        return tuple(r[0] for r in _STEM_CONN.execute("SELECT term FROM sv"))


def _lean_busy(lean, *, mathlib_only: bool = False) -> bool:
    if lean is None:
        return False
    fn = getattr(lean, "is_busy", None)
    if callable(fn):
        try:
            return bool(fn(mathlib_only=mathlib_only))
        except TypeError:
            return bool(fn())
    warming = getattr(lean, "warming", None)
    lock = getattr(lean, "lock", None)
    proc = getattr(lean, "proc", "unset")
    autowarm = getattr(lean, "autowarm", False)
    stamp_fn = getattr(lean, "_stamp", None)
    stale = callable(stamp_fn) and hasattr(lean, "version") and stamp_fn() != lean.version
    return bool(
        (warming is not None and not warming.done())
        or (lock is not None and lock.locked())
        or (autowarm and (proc is None or (proc != "unset" and proc.returncode is not None)))
        or stale
    )


def _lean_name(parts) -> str:
    if isinstance(parts, str):
        return parts
    out = []
    for c in parts:
        s = str(c).strip("«»")
        out.append(f"«{s}»" if s and not (s[0].isalpha() or s[0] == "_") else s)
    return ".".join(out)


CACHE_SCHEMA = "2"
_CONTENTLESS_OPT = ", content='', contentless_delete=1" if sqlite3.sqlite_version_info >= (3, 43, 0) else ""


class NLIndex:
    def __init__(self, denied_sources: set[str] | None = None, summaries: dict | None = None,
                 mathlib: bool = False, cache_path: str | None = None):
        self.denied = set(denied_sources or [])
        # also index Mathlib's docstrings (dogfooding 2026-12-01: Mathlib's incenter–excenter lemma
        # was not found by a query naming it, because Mathlib was not indexed)
        self.mathlib = mathlib
        # AI-written descriptions by statement name: a summary string, or a dict with "summary",
        # "uses" and "names" (retrieval aids, not verified; ADR 0014)
        self.summaries = dict(summaries or {})
        self.cache_path: str | None = cache_path
        self.memo_spec: tuple[str, str, str] | None = None  # (keys_path, sources_path, memo_root)
        self.memo_local_path: str | None = None
        self.memo_stamp: tuple = ()
        self.mathlib_briefs: dict[str, dict] = {}
        self._non_memo_version: tuple | None = None
        self._summaries_digest: str | None = None
        self.db = None
        self.served_db = None
        self.served_docs: list[dict] | None = None
        self.served_version = None
        self.memo_modules: dict[str, str] = {}
        self.version = None  # the corpus version (`LeanServer.refresh`) the index was built from
        self.lock = asyncio.Lock()

    async def fetch(self, lean, op: str = "nl_page", **extra) -> list[dict]:
        """The documents of every served statement (`nl_page`), or of Mathlib's declarations
        (`mathlib_doc_page`; with `undocumented=True` also the theorems without a docstring)."""
        docs, start = [], 0
        while True:
            page = await lean.request({"op": op, "start": start} | extra)
            if not page.get("ok"):
                raise ValueError(page.get("error", "natural-language catalog unavailable"))
            docs += page["docs"]
            if page["done"]:
                return docs
            start = page["next"]

    def _summaries_sig(self) -> str:
        if self._summaries_digest is None:
            payload = json.dumps(self.summaries, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
            self._summaries_digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        return self._summaries_digest

    def _non_memo_stamp(self, lean) -> tuple | None:
        watch = getattr(lean, "watch", None)
        if not watch or not callable(getattr(lean, "_stamp", None)):
            return None
        memo_paths = set()
        if self.memo_spec:
            memo_paths.update(os.path.abspath(p) for p in self.memo_spec[:2] if p)
        if self.memo_local_path:
            memo_paths.add(os.path.abspath(self.memo_local_path))
        return tuple(
            os.stat(p).st_mtime_ns if os.path.exists(p) else None
            for p in watch if os.path.abspath(p) not in memo_paths
        )

    def _memo_stamp(self) -> tuple:
        if not self.memo_spec:
            return ()
        keys_path, sources_path, memo_root = self.memo_spec
        memo_dir = os.path.join(memo_root, "AquiferMemo")
        files = []
        if os.path.isdir(memo_dir):
            for fn in sorted(os.listdir(memo_dir)):
                if fn.endswith(".lean"):
                    files.append((fn, os.stat(os.path.join(memo_dir, fn)).st_mtime_ns))
        return (
            os.stat(keys_path).st_mtime_ns if os.path.exists(keys_path) else None,
            os.stat(sources_path).st_mtime_ns if os.path.exists(sources_path) else None,
            tuple(files),
        )

    def _memo_docs_from_disk(self) -> list[dict]:
        if not self.memo_spec:
            return []
        keys_path, sources_path, memo_root = self.memo_spec
        memo_dir = os.path.join(memo_root, "AquiferMemo")
        if not (os.path.exists(keys_path) and os.path.isdir(memo_dir)):
            return []
        keys_by_name: dict[str, tuple[str, str]] = {}
        with open(keys_path, encoding="utf-8") as kf:
            for line in kf:
                if not line.startswith("{"):
                    continue
                k = json.loads(line)
                if k.get("h0"):
                    keys_by_name[_lean_name(k["n"])] = (
                        "v0:stmt:" + k["h0"].rsplit(":", 1)[-1],
                        _lean_name(k.get("mod") or []),
                    )
        sources_by_name: dict[str, tuple[str, list[str]]] = {}
        if os.path.exists(sources_path):
            with open(sources_path, encoding="utf-8") as sf:
                for line in sf:
                    if not line.startswith("{"):
                        continue
                    s = json.loads(line)
                    sids = [x["id"] for x in (s.get("sources") or []) if isinstance(x, dict) and x.get("id")]
                    sources_by_name[_lean_name(s["n"])] = (s.get("role", "memo"), sids)
        docs: list[dict] = []
        for fn in sorted(os.listdir(memo_dir)):
            if not fn.endswith(".lean"):
                continue
            text = memo.read(os.path.join(memo_dir, fn))
            mod_doc = memo.module_doc(text)
            file_mod = f"AquiferMemo.{fn[:-5]}"
            for e in memo.doc_entries(text):
                nm = e["name"]
                if nm not in keys_by_name:
                    continue
                sid, key_mod = keys_by_name[nm]
                role, sids = sources_by_name.get(nm, ("memo", []))
                docs.append({
                    "name": nm,
                    "id": sid,
                    "corpus": "memo",
                    "module": key_mod or file_mod,
                    "role": role,
                    "status": "proved" if e["kind"] == "theorem" else "definition",
                    "trust": "unknown",
                    "sources": sids,
                    "type": e["type"],
                    "doc": e["doc"],
                    "module_doc": mod_doc,
                    "dep_docs": [],
                })
        return hide_denied(docs, self.denied)

    def _doc_rows(self, d: dict) -> tuple[tuple, tuple, tuple | None, tuple]:
        desc = self.summaries.get(d["name"], "")
        if isinstance(desc, str):
            desc = {"summary": desc}
        summary = desc.get("summary", "")
        uses = "\n".join(list(desc.get("uses") or []) + list(desc.get("names") or []))
        words = d.get("words", name_words(d["name"]))
        words = f"{words} {name_gloss(words)}".strip()
        if d.get("hidden_problem"):
            # AI-written descriptions occasionally name the competition (ADR 0014)
            summary, uses = COMPETITION.sub(" ", summary), COMPETITION.sub(" ", uses)
        raw_obj = {k: d[k] for k in (
            "name", "id", "corpus", "module", "role", "status", "trust", "axioms",
            "sources", "type", "doc", "module_doc") if d.get(k) is not None}
        if summary:
            raw_obj["summary"] = summary
        doc_row = (d["name"], json.dumps(raw_obj, ensure_ascii=False, separators=(",", ":")))
        nl_row = (
            words, summary, uses, spell_greek(d.get("doc") or ""),
            spell_greek("\n".join(d.get("dep_docs") or [])), spell_greek(d.get("module_doc") or ""),
            d.get("type") or d.get("type_words") or "",
        )
        nm_row = None
        if d.get("type_words") and not d.get("doc"):
            nw = name_words(d["name"])
            nm_row = (f"{nw} {name_gloss(nw)}", d["type_words"])
        sym_row = (
            sym_terms(d.get("sym_name", d["name"]) + " " + (d.get("type") or d.get("sym_type") or "")),
        )
        return doc_row, nl_row, nm_row, sym_row

    def _insert_docs(self, db: sqlite3.Connection, docs: list[dict], *, with_served: bool = False) -> None:
        base_id = db.execute("SELECT coalesce(max(id), 0) FROM nl_docs").fetchone()[0]
        doc_rows, nl_rows, nm_rows, sym_rows, served_rows = [], [], [], [], []
        for offset, d in enumerate(docs, start=1):
            doc_id = base_id + offset
            doc_r, nl_r, nm_r, sym_r = self._doc_rows(d)
            doc_rows.append((doc_id, *doc_r))
            nl_rows.append((doc_id, *nl_r))
            if nm_r is not None:
                nm_rows.append((doc_id, *nm_r))
            sym_rows.append((doc_id, *sym_r))
            if with_served and d.get("corpus") != "mathlib":
                served_rows.append((d["name"], d.get("corpus") or "", json.dumps(d, ensure_ascii=False)))
        db.executemany("INSERT INTO nl_docs (id, name, raw) VALUES (?,?,?)", doc_rows)
        db.executemany(
            "INSERT INTO nl (rowid, words, summary, uses, doc, dep_docs, module_doc, type) VALUES (?,?,?,?,?,?,?,?)",
            nl_rows,
        )
        if nm_rows:
            db.executemany("INSERT INTO nm (rowid, words, type_words) VALUES (?,?,?)", nm_rows)
        db.executemany("INSERT INTO sym (rowid, tokens) VALUES (?,?)", sym_rows)
        if served_rows:
            db.executemany("INSERT OR REPLACE INTO nl_served VALUES (?,?,?)", served_rows)

    def _build_db(self, docs: list[dict], *, path: str = ":memory:") -> sqlite3.Connection:
        db = sqlite3.connect(path, check_same_thread=False, timeout=5.0)
        if path != ":memory:":
            db.execute("PRAGMA journal_mode=OFF")
            db.execute("PRAGMA synchronous=OFF")
            db.execute("PRAGMA temp_store=MEMORY")
        db.execute("CREATE TABLE nl_docs (id INTEGER PRIMARY KEY, name TEXT, raw TEXT)")
        db.execute("CREATE INDEX nl_docs_name ON nl_docs(name)")
        db.execute(f"CREATE VIRTUAL TABLE nl USING fts5(words, summary, uses, doc, dep_docs, module_doc, type"
                   f"{_CONTENTLESS_OPT}, tokenize='porter unicode61 remove_diacritics 2')")
        # identifiers, numbers and symbols of the name and type (formulas in a query)
        db.execute(f"CREATE VIRTUAL TABLE sym USING fts5(tokens{_CONTENTLESS_OPT})")
        db.execute(f"CREATE VIRTUAL TABLE nm USING fts5(words, type_words{_CONTENTLESS_OPT}, "
                   f"tokenize='porter unicode61 remove_diacritics 2')")
        db.execute("CREATE VIRTUAL TABLE nl_vocab USING fts5vocab(nl, row)")
        if path != ":memory:":
            db.execute("CREATE TABLE nl_meta (key TEXT PRIMARY KEY, value TEXT)")
            db.execute("CREATE TABLE nl_served (name TEXT PRIMARY KEY, corpus TEXT, doc_json TEXT)")
            db.execute("CREATE TABLE nl_mathlib_brief (name TEXT PRIMARY KEY, brief_json TEXT)")
        self._insert_docs(db, docs, with_served=(path != ":memory:"))
        db.commit()
        return db

    def _delete_from_fts(self, db: sqlite3.Connection, names: list[str]) -> None:
        if not names:
            return
        for i in range(0, len(names), 400):
            chunk = names[i:i + 400]
            marks = ", ".join("?" * len(chunk))
            rowids = [r[0] for r in db.execute(f"SELECT id FROM nl_docs WHERE name IN ({marks})", chunk)]
            if rowids:
                rmarks = ", ".join("?" * len(rowids))
                for tbl in ("nl", "sym", "nm"):
                    db.execute(f"DELETE FROM {tbl} WHERE rowid IN ({rmarks})", rowids)
                db.execute(f"DELETE FROM nl_docs WHERE id IN ({rmarks})", rowids)

    def _write_meta(self, db: sqlite3.Connection, *, has_mathlib: bool, version, served_version,
                    non_memo_version, memo_stamp: tuple, memo_modules: dict[str, str]) -> None:
        meta = {
            "schema_version": CACHE_SCHEMA,
            "mathlib": "1" if has_mathlib else "0",
            "denied": json.dumps(sorted(self.denied)),
            "summaries_sig": self._summaries_sig(),
            "version": json.dumps(list(version) if isinstance(version, tuple) else version),
            "served_version": json.dumps(list(served_version) if isinstance(served_version, tuple) else served_version),
            "non_memo_version": json.dumps(list(non_memo_version) if isinstance(non_memo_version, tuple) else non_memo_version),
            "memo_stamp": json.dumps(memo_stamp),
            "memo_modules": json.dumps(memo_modules, ensure_ascii=False),
        }
        db.executemany("INSERT OR REPLACE INTO nl_meta VALUES (?,?)", list(meta.items()))

    def _save_cache_locked(self, docs: list[dict], served_docs: list[dict], version, served_version,
                           *, has_mathlib: bool, non_memo_version) -> None:
        if not self.cache_path:
            return
        os.makedirs(os.path.dirname(os.path.abspath(self.cache_path)), exist_ok=True)
        tmp = f"{self.cache_path}.tmp.{os.getpid()}"
        conn = self._build_db(docs, path=tmp)
        try:
            memo_modules = {d["name"]: d.get("module") or "" for d in served_docs if d.get("corpus") == "memo"}
            memo_stamp = self._memo_stamp()
            self._write_meta(
                conn, has_mathlib=has_mathlib, version=version, served_version=served_version,
                non_memo_version=non_memo_version, memo_stamp=memo_stamp, memo_modules=memo_modules,
            )
            if self.mathlib_briefs:
                conn.executemany(
                    "INSERT OR REPLACE INTO nl_mathlib_brief VALUES (?,?)",
                    [(k, json.dumps(v, ensure_ascii=False)) for k, v in self.mathlib_briefs.items()],
                )
            conn.execute("PRAGMA journal_mode=WAL")
            conn.commit()
        finally:
            conn.close()
        if self.served_db is not None and self.served_db is not self.db:
            self.served_db.close()
        if self.db is not None:
            self.db.close()
        self.served_db = None
        self.db = None
        os.replace(tmp, self.cache_path)
        conn = sqlite3.connect(self.cache_path, check_same_thread=False, timeout=5.0)
        self.served_docs = list(served_docs)
        self.served_version = served_version
        if has_mathlib or not self.mathlib:
            self.db = conn
            self.version = version
            self._non_memo_version = non_memo_version
        if not has_mathlib:
            self.served_db = conn
        self.memo_stamp = self._memo_stamp()
        self.memo_modules = {d["name"]: d.get("module") or "" for d in served_docs if d.get("corpus") == "memo"}

    def _load_cache_locked(self, *, need_mathlib: bool) -> bool:
        if not self.cache_path or not os.path.exists(self.cache_path):
            return False
        conn: sqlite3.Connection | None = None
        try:
            conn = sqlite3.connect(self.cache_path, check_same_thread=False, timeout=5.0)
            has_meta = conn.execute(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name='nl_meta'"
            ).fetchone()
            if not has_meta:
                conn.close()
                return False
            meta = dict(conn.execute("SELECT key, value FROM nl_meta").fetchall())
            if (meta.get("schema_version") != CACHE_SCHEMA
                    or json.loads(meta.get("denied", "[]")) != sorted(self.denied)
                    or meta.get("summaries_sig") != self._summaries_sig()):
                conn.close()
                return False
            served_docs = [json.loads(r[0]) for r in conn.execute("SELECT doc_json FROM nl_served")]
            briefs = {n: json.loads(j) for n, j in conn.execute("SELECT name, brief_json FROM nl_mathlib_brief")}
            has_mathlib = meta.get("mathlib") == "1"
            raw_sv = json.loads(meta.get("served_version", "null"))
            raw_v = json.loads(meta.get("version", "null"))
            raw_nm = json.loads(meta.get("non_memo_version", "null"))
            raw_ms = json.loads(meta.get("memo_stamp", "[]"))
            served_version = tuple(raw_sv) if isinstance(raw_sv, list) else raw_sv
            version = tuple(raw_v) if isinstance(raw_v, list) else raw_v
            non_memo_version = tuple(raw_nm) if isinstance(raw_nm, list) else raw_nm
            memo_stamp = tuple(
                tuple(tuple(x) for x in item) if isinstance(item, list) else item
                for item in raw_ms
            ) if isinstance(raw_ms, list) else ()
        except (sqlite3.Error, ValueError, TypeError):
            if conn is not None:
                conn.close()
            return False
        self.served_docs = served_docs
        self.served_version = served_version
        self.memo_stamp = memo_stamp
        self.memo_modules = {d["name"]: d.get("module") or "" for d in served_docs if d.get("corpus") == "memo"}
        self.mathlib_briefs = briefs
        if need_mathlib and not has_mathlib:
            if self.served_db is not None and self.served_db is not self.db:
                self.served_db.close()
            self.served_db = conn
            return False
        if self.db is not None and self.db is not self.served_db:
            self.db.close()
        self.db = conn
        if not has_mathlib:
            self.served_db = conn
        self.version = version
        self._non_memo_version = non_memo_version
        return True

    def _maybe_refresh_memo_locked(self) -> None:
        if not self.memo_spec:
            return
        cur = self._memo_stamp()
        if cur == self.memo_stamp:
            return
        memo_docs = self._memo_docs_from_disk()
        old_names = [d["name"] for d in (self.served_docs or []) if d.get("corpus") == "memo"]
        if self.served_docs is not None:
            self.served_docs = [d for d in self.served_docs if d.get("corpus") != "memo"] + memo_docs
        self.memo_modules = {d["name"]: d.get("module") or "" for d in (self.served_docs or memo_docs)
                             if d.get("corpus") == "memo"}
        for conn in {c for c in (self.db, self.served_db) if c is not None}:
            try:
                has_served = conn.execute(
                    "SELECT 1 FROM sqlite_master WHERE type='table' AND name='nl_served'"
                ).fetchone() is not None
                if has_served and not old_names:
                    old_names = [r[0] for r in conn.execute("SELECT name FROM nl_served WHERE corpus = 'memo'")]
                self._delete_from_fts(conn, old_names)
                if has_served:
                    conn.execute("DELETE FROM nl_served WHERE corpus = 'memo'")
                self._insert_docs(conn, memo_docs, with_served=has_served)
                if has_served:
                    conn.execute("INSERT OR REPLACE INTO nl_meta VALUES (?,?)",
                                 ("memo_stamp", json.dumps(cur)))
                    conn.execute("INSERT OR REPLACE INTO nl_meta VALUES (?,?)",
                                 ("memo_modules", json.dumps(self.memo_modules, ensure_ascii=False)))
                conn.commit()
            except sqlite3.Error:
                pass
        self.memo_stamp = cur

    def try_load_cache(self) -> bool:
        """Load cached `served_docs` (and refresh memo rows from disk if needed) without Lean."""
        if self.served_docs is None:
            self._load_cache_locked(need_mathlib=False)
        if self.served_docs is not None:
            self._maybe_refresh_memo_locked()
            return True
        return False

    def try_refresh_memo(self) -> None:
        if self.served_docs is not None or self.db is not None:
            self._maybe_refresh_memo_locked()

    def load(self, docs: list[dict]) -> None:
        db = self._build_db(docs)
        served = [d for d in docs if d.get("corpus") != "mathlib"]
        self.memo_modules = {d["name"]: d.get("module") or "" for d in docs if d.get("corpus") == "memo"}
        if self.served_db is not None and self.served_db is not self.db:
            self.served_db.close()
        if self.db is not None:
            self.db.close()
        self.db = db
        self.served_docs = served
        self.served_db = self._build_db(served) if len(served) < len(docs) else db

    async def ensure_served(self, lean, *, need_db: bool = True) -> tuple[list[dict], sqlite3.Connection | None]:
        """Load the served-statements catalog (`nl_page`, without Mathlib's 230k declarations) for
        target exploration and category-scoped search. Reuses the full index when already built."""
        async with self.lock:
            if self.served_docs is None:
                self._load_cache_locked(need_mathlib=False)
            if self.served_docs is not None:
                self._maybe_refresh_memo_locked()
                stamp_fn = getattr(lean, "_stamp", None) if lean is not None else None
                stamp = stamp_fn() if callable(stamp_fn) else None
                if lean is None or (stamp is not None and self.served_version == stamp) or _lean_busy(lean):
                    if need_db and self.served_db is None:
                        self.served_db = self._build_db(self.served_docs)
                    return self.served_docs, self.served_db
            version = self.served_version if lean is None else await lean.refresh()
            if self.served_docs is None or (need_db and self.served_db is None) or (
                lean is not None and self.served_version != version
            ):
                if self.served_docs is None or (lean is not None and self.served_version != version):
                    docs = hide_denied(await self.fetch(lean), self.denied)
                    self.served_docs = docs
                    self.served_version = version
                    self.memo_stamp = self._memo_stamp()
                    self.memo_modules = {d["name"]: d.get("module") or "" for d in docs if d.get("corpus") == "memo"}
                    if self.cache_path and self.db is None:
                        self._save_cache_locked(
                            docs, docs, version, version, has_mathlib=False,
                            non_memo_version=self._non_memo_stamp(lean),
                        )
                    elif self.cache_path and self.db is not None:
                        self._update_served_in_db_locked(docs, version)
                if need_db and self.served_db is None:
                    self.served_db = self._build_db(self.served_docs)
            return self.served_docs, self.served_db

    def _update_served_in_db_locked(self, served_docs: list[dict], version) -> None:
        if self.served_db is not None and self.served_db is not self.db:
            self.served_db.close()
        self.served_db = None
        if self.db is None:
            return
        try:
            has_served = self.db.execute(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name='nl_served'"
            ).fetchone() is not None
            old_names = ([r[0] for r in self.db.execute("SELECT name FROM nl_served")]
                         if has_served else [])
            self._delete_from_fts(self.db, old_names)
            if has_served:
                self.db.execute("DELETE FROM nl_served")
            self._insert_docs(self.db, served_docs, with_served=has_served)
            if has_served:
                self._write_meta(
                    self.db, has_mathlib=self.mathlib, version=version, served_version=version,
                    non_memo_version=self._non_memo_version, memo_stamp=self._memo_stamp(),
                    memo_modules=self.memo_modules,
                )
            self.db.commit()
            self.version = version
            if not self.mathlib:
                self.served_db = self.db
        except sqlite3.Error:
            pass

    async def build(self, lean, version=None) -> None:
        cur_non_memo = self._non_memo_stamp(lean)
        if (self.db is not None and self.mathlib and self._non_memo_version is not None
                and cur_non_memo == self._non_memo_version):
            served_docs = hide_denied(await self.fetch(lean), self.denied)
            self.served_docs = served_docs
            self.served_version = version
            self.memo_stamp = self._memo_stamp()
            self.memo_modules = {d["name"]: d.get("module") or "" for d in served_docs if d.get("corpus") == "memo"}
            self._update_served_in_db_locked(served_docs, version)
            return
        if self.served_docs is not None and version is not None and self.served_version == version:
            served_docs = list(self.served_docs)
            reuse_served_db = self.served_db
        else:
            served_docs = hide_denied(await self.fetch(lean), self.denied)
            reuse_served_db = None
        docs = list(served_docs)
        if self.mathlib:
            served_names = {d["name"] for d in served_docs}
            docs += [mathlib_doc(d) for d in await self.fetch(lean, "mathlib_doc_page", undocumented=True)
                     if d["name"] not in served_names and not is_alias(d)]
        if cur_non_memo != self._non_memo_version:
            self.mathlib_briefs = {}
        if self.cache_path:
            self._save_cache_locked(
                docs, served_docs, version, version, has_mathlib=self.mathlib,
                non_memo_version=cur_non_memo,
            )
            return
        if not self.mathlib and reuse_served_db is not None:
            if self.db is not None and self.db is not reuse_served_db:
                self.db.close()
            self.db = reuse_served_db
            self.served_docs = served_docs
            self.served_version = version
            self._non_memo_version = cur_non_memo
            self.memo_stamp = self._memo_stamp()
            self.memo_modules = {d["name"]: d.get("module") or "" for d in served_docs if d.get("corpus") == "memo"}
            return
        db = self._build_db(docs)
        if self.db is not None and self.db is not self.served_db:
            self.db.close()
        self.db = db
        self.served_docs = served_docs
        if reuse_served_db is not None:
            self.served_db = reuse_served_db
        else:
            if self.served_db is not None and self.served_db is not db:
                self.served_db.close()
            self.served_db = self._build_db(served_docs) if len(served_docs) < len(docs) else db
        self.served_version = version
        self._non_memo_version = cur_non_memo
        self.memo_stamp = self._memo_stamp()
        self.memo_modules = {d["name"]: d.get("module") or "" for d in served_docs if d.get("corpus") == "memo"}

    def memo_coverage(self, memo: list[str], q: str, db=None,
                      refs: list[str] | None = None) -> tuple[dict[str, float], float]:
        """IDF-weighted query coverage in `[0, 1]` for each memo entry whose own text
        (`MEMO_COLUMNS`) matches at least `MEMO_MIN_TERMS` distinct terms of `q`, together with
        the maximum coverage seen across `memo` and `refs`."""
        if not memo or not q:
            return {}, 0.0
        conn = self.db if db is None else db
        n_docs = conn.execute("SELECT coalesce(max(id), 1) FROM nl_docs").fetchone()[0] or 1
        has_vocab = conn.execute(
            "SELECT 1 FROM sqlite_master WHERE name = 'nl_vocab'").fetchone() is not None
        weights: dict[str, float] = {}
        for term in q.split(" OR "):
            word = term.strip('"')
            if has_vocab:
                df = max((r[0] for st in _fts_stems(word)
                          for r in conn.execute("SELECT doc FROM nl_vocab WHERE term = ?", (st,))), default=0)
            else:
                df = conn.execute("SELECT count(*) FROM nl WHERE nl MATCH ?", (term,)).fetchone()[0]
            if df > 0:
                weights[term] = math.log1p(n_docs / df)
        total_idf = sum(weights.values())
        if total_idf <= 0:
            return {}, 0.0
        candidates = list(dict.fromkeys([*memo, *(refs or ())]))
        marks = ", ".join("?" * len(candidates))
        count = dict.fromkeys(candidates, 0)
        matched_idf = dict.fromkeys(candidates, 0.0)
        for term, w in weights.items():
            for (name,) in conn.execute(
                    f"SELECT d.name FROM nl JOIN nl_docs d ON d.id = nl.rowid "
                    f"WHERE nl MATCH ? AND d.name IN ({marks})",
                    (f"{MEMO_COLUMNS} : {term}", *candidates)):
                count[name] += 1
                matched_idf[name] += w
        best_cov = max((matched_idf[c] / total_idf for c in candidates), default=0.0)
        covs = {m: matched_idf[m] / total_idf for m in memo if count[m] >= MEMO_MIN_TERMS}
        return covs, best_cov

    def memo_matches(self, memo: list[str], q: str, db=None,
                     refs: list[str] | None = None) -> list[str]:
        """The memo entries among `memo` whose own text (`MEMO_COLUMNS`) meets `MEMO_MIN_TERMS`,
        `MEMO_MIN_COV`, and `MEMO_MIN_REL_COV` of the best match's coverage."""
        covs, best_cov = self.memo_coverage(memo, q, db=db, refs=refs)
        floor = max(MEMO_MIN_COV, MEMO_MIN_REL_COV * best_cov)
        return [m for m, cov in covs.items() if cov >= floor]

    async def search(self, lean, query: str, limit: int, proved_only: bool = False,
                     parts: tuple[str, ...] = ("words", "symbols", "phrases"),
                     imports: list[str] | None = None,
                     category: str | None = None, unproven_only: bool = False,
                     categories: dict[str, str] | None = None,
                     external_proofs: dict | None = None) -> list[dict]:
        scoped = bool(category or unproven_only)
        if scoped:
            _, db = await self.ensure_served(lean)
        else:
            async with self.lock:
                if self.db is None:
                    self._load_cache_locked(need_mathlib=self.mathlib)
                if self.db is not None:
                    self._maybe_refresh_memo_locked()
                if lean is None:
                    if self.db is None:
                        await self.build(None, version=self.version)
                elif callable(getattr(lean, "_stamp", None)):
                    stamp = lean._stamp()
                    if self.db is None or (self.version != stamp and not _lean_busy(lean)):
                        version = await lean.refresh()
                        if self.db is None or self.version != version:
                            await self.build(lean, version=version)
                            self.version = version
                else:
                    version = await lean.refresh()
                    if self.db is None or self.version != version:
                        await self.build(lean, version=version)
                        self.version = version
            db = self.db
        # Reciprocal rank fusion of the word ranking and the symbol ranking: a description in
        # words and a formula in the same query both count.
        depth = max(DEPTH, limit * 4) if not scoped else max(DEPTH * 3, limit * 10)
        scores: dict[str, float] = {}
        q = fts_query(query) if "words" in parts else ""
        word_ranked: list[str] = []
        if q:
            w = ", ".join(str(x) for x in WEIGHTS)
            word_ranked = [name for (name,) in db.execute(
                f"SELECT d.name FROM nl JOIN nl_docs d ON d.id = nl.rowid "
                f"WHERE nl MATCH ? ORDER BY bm25(nl, {w}), d.name LIMIT ?",
                (q, max(depth, PHRASE_AMONG, MEMO_POOL)))]
            for r, name in enumerate(word_ranked[:depth]):
                scores[name] = scores.get(name, 0) + WORD_WEIGHT / (RRF_K + r + 1)
        nm_ranked: list[str] = []
        if q and NAME_WEIGHT and not scoped:
            nm_ranked = [name for (name,) in db.execute(
                "SELECT d.name FROM nm JOIN nl_docs d ON d.id = nm.rowid "
                "WHERE nm MATCH ? ORDER BY bm25(nm, 2.0, 2.0), d.name LIMIT ?",
                (q, max(depth, PHRASE_AMONG)))]
            for r, name in enumerate(nm_ranked[:depth]):
                scores[name] = scores.get(name, 0) + NAME_WEIGHT / (RRF_K + r + 1)
        if q and not scoped:
            pool = set(word_ranked[:MEMO_POOL])
            preferred = set(imports or [])
            imported = {name for name, module in self.memo_modules.items() if module in preferred}
            covs, best_cov = self.memo_coverage(
                [name for name in self.memo_modules if name in pool or name in imported],
                q, db=db, refs=word_ranked[:20] + nm_ranked[:10])
            pool_floor = max(MEMO_MIN_COV, MEMO_MIN_REL_COV * best_cov)
            # An explicitly imported memo can score even outside the global word ranking.
            for scope, min_cov in ((pool, pool_floor), (imported, MEMO_MIN_COV)):
                matches = [name for name, cov in covs.items() if name in scope and cov >= min_cov]
                if not matches:
                    continue
                marks = ", ".join("?" * len(matches))
                # In the global pool, order by IDF coverage before truncating to `MEMO_DEPTH` (tie-breaking
                # by BM25) so partial-match memos from other modules with shorter docs cannot fill
                # `MEMO_DEPTH` ahead of a full-coverage memo (`sum_wt`). Imported scopes use `MEMO_MIN_COV`
                # so multi-clause queries (`cross_eq_sum`) still surface by BM25.
                bm25_ranked = [name for (name,) in db.execute(
                    f"SELECT d.name FROM nl JOIN nl_docs d ON d.id = nl.rowid "
                    f"WHERE nl MATCH ? AND d.name IN ({marks}) "
                    f"ORDER BY bm25(nl, {w}), d.name",
                    (f"{MEMO_COLUMNS} : ({q})", *matches))]
                if scope is pool:
                    bm25_ranked = [name for _, name in sorted(
                        enumerate(bm25_ranked),
                        key=lambda ir: (-round(covs[ir[1]], 9), ir[0]))]
                for r, name in enumerate(bm25_ranked[:MEMO_DEPTH]):
                    rel = min(1.0, covs[name] / best_cov) if best_cov > 0 else 1.0
                    scores[name] = scores.get(name, 0) + MEMO_WEIGHT * (rel ** 2) / (RRF_K + r + 1)
        pq = phrase_query(query) if "phrases" in parts else ""
        if pq and (q == "" or word_ranked):
            # among the word matches only: a document that matches one phrase of the query and
            # little else ("prime factors" in an `induct_unfolding`) is not a result (Q-NL-1)
            words = word_ranked[:max(PHRASE_AMONG, depth if scoped else PHRASE_AMONG)]
            w = ", ".join(str(x) for x in WEIGHTS)
            among = f" AND d.name IN ({', '.join('?' * len(words))})" if words else ""
            for r, (name,) in enumerate(db.execute(
                    f"SELECT d.name FROM nl JOIN nl_docs d ON d.id = nl.rowid "
                    f"WHERE nl MATCH ?{among} ORDER BY bm25(nl, {w}), d.name LIMIT ?",
                    (f"{MEMO_COLUMNS} : ({pq})", *words, depth))):
                scores[name] = scores.get(name, 0) + PHRASE_WEIGHT / (RRF_K + r + 1)
        if pq and nm_ranked and not scoped:
            # undocumented Mathlib theorems get the same phrase boost among their own top matches,
            # keeping `nm_ranked` order so full-query matches stay ahead of short partial names
            top_nm = nm_ranked[:PHRASE_AMONG]
            marks = ", ".join("?" * len(top_nm))
            matched = {name for (name,) in db.execute(
                f"SELECT d.name FROM nm JOIN nl_docs d ON d.id = nm.rowid "
                f"WHERE nm MATCH ? AND d.name IN ({marks})",
                (f"words : ({pq})", *top_nm))}
            for r, name in enumerate([n for n in top_nm if n in matched][:depth]):
                scores[name] = scores.get(name, 0) + PHRASE_WEIGHT / (RRF_K + r + 1)
        sq = " OR ".join(sorted(set(sym_terms(query).split()))) if "symbols" in parts else ""
        if sq:
            weight = SYM_WEIGHT * (1 + FORMULA_BOOST * formula_share(query))
            for r, (name,) in enumerate(db.execute(
                    "SELECT d.name FROM sym JOIN nl_docs d ON d.id = sym.rowid "
                    "WHERE sym MATCH ? ORDER BY sym.rank, d.name LIMIT ?", (sq, depth))):
                scores[name] = scores.get(name, 0) + weight / (RRF_K + r + 1)
        out = []
        cats = categories or {}
        ext = external_proofs or {}
        want_cat = None if not category or category == "all" else category
        for name in sorted(scores, key=lambda n: (-scores[n], n)):
            (raw,) = db.execute("SELECT raw FROM nl_docs WHERE name = ?", (name,)).fetchone()
            d = json.loads(raw)
            if proved_only and d.get("status") != "proved":
                continue
            if unproven_only and (d.get("status") != "unproven" or ext.get(name)):
                continue
            if want_cat and cats.get(name) != want_cat:
                continue
            out.append({"name": d["name"], "id": d.get("id"), "type": d.get("type"), "status": d.get("status"),
                        "trust": d.get("trust"), "corpus": d.get("corpus"), "role": d.get("role"),
                        "import": d.get("module"), "sources": d.get("sources"), "about": snippet(d),
                        "about_is_ai_summary": bool(d.get("summary")),
                        "match": "natural_language"})
            if len(out) >= limit:
                break
        return await self._describe_results(lean, out, proved_only)

    def _cache_mathlib_briefs(self, described: list[dict]) -> None:
        if not described:
            return
        new_rows = []
        for x in described:
            brief = {k: x[k] for k in ("type", "trust", "axioms", "status") if k in x}
            self.mathlib_briefs[x["name"]] = brief
            new_rows.append((x["name"], json.dumps(brief, ensure_ascii=False)))
        if self.db is not None and self.cache_path:
            try:
                has_tbl = self.db.execute(
                    "SELECT 1 FROM sqlite_master WHERE type='table' AND name='nl_mathlib_brief'"
                ).fetchone() is not None
                if has_tbl:
                    self.db.executemany("INSERT OR REPLACE INTO nl_mathlib_brief VALUES (?,?)", new_rows)
                    self.db.commit()
            except sqlite3.Error:
                pass

    async def _describe_results(self, lean, out: list[dict], proved_only: bool) -> list[dict]:
        mathlib_items = [r for r in out if r["corpus"] == "mathlib"]
        if not mathlib_items:
            return out
        # Use cached decl_briefs when available; only query Lean for uncached items when not busy.
        uncached = [r for r in mathlib_items if r["name"] not in self.mathlib_briefs]
        described_by_name: dict[str, dict | None] = {}
        for r in mathlib_items:
            if r["name"] in self.mathlib_briefs:
                b = self.mathlib_briefs[r["name"]]
                x = r | {"type": b.get("type"), "trust": b.get("trust"), "axioms": b.get("axioms"),
                         "status": b.get("status", r["status"]), "id": None, "sources": []}
                described_by_name[r["name"]] = None if (proved_only and x["status"] != "proved") else x
        if uncached:
            if _lean_busy(lean, mathlib_only=True):
                for r in uncached:
                    described_by_name[r["name"]] = r | {"trust": "unknown", "id": None, "sources": []}
            else:
                fetched = await self.describe_mathlib(lean, uncached, proved_only)
                by_fetched = {x["name"]: x for x in fetched}
                self._cache_mathlib_briefs(fetched)
                for r in uncached:
                    described_by_name[r["name"]] = by_fetched.get(r["name"])
        kept = []
        for r in out:
            if r["corpus"] == "mathlib":
                item = described_by_name.get(r["name"])
                if item is not None:
                    kept.append(item)
            else:
                kept.append(r)
        return kept

    @staticmethod
    async def describe_mathlib(lean, out: list[dict], proved_only: bool) -> list[dict]:
        """Type, axioms and trust of the Mathlib results shown (AGENTS.md §2 invariant 4)."""
        names = [r["name"] for r in out if r["corpus"] == "mathlib"]
        if not names:
            return out
        r = await getattr(lean, "request_mathlib", lean.request)({"op": "decl_brief", "names": names})
        if not r.get("ok"):
            raise ValueError(r.get("error", "decl_brief failed"))
        brief = {b["name"]: b for b in r["decls"]}
        kept = []
        for x in out:
            if x["corpus"] == "mathlib":
                b = brief.get(x["name"], {})
                x = x | {"type": b.get("type"), "trust": b.get("trust"), "axioms": b.get("axioms"),
                         "status": b.get("status", x["status"]), "id": None, "sources": []}
                if proved_only and x["status"] != "proved":
                    continue
            kept.append(x)
        return kept


def load_summaries(paths: list[str]) -> dict[str, dict]:
    """`summarize.py` output files (one JSON object per line: name, and summary and/or uses and
    names, with model and date). Files are merged per name; later files add to earlier ones."""
    out: dict[str, dict] = {}
    for p in paths:
        with open(p) as f:
            for line in f:
                r = json.loads(line)
                d = out.setdefault(r["name"], {})
                for k in ("summary", "uses", "names"):
                    if r.get(k):
                        d[k] = r[k]
    return out


def goal_query(goal: dict) -> str:
    """A natural-language query from an open goal of `check` (ADR 0014): the goal's text, the
    words of the solver's own definitions it mentions, and their docstrings. The solver does not
    have to write a query: what it already wrote is the query. A constant's namespace is left
    out: it names the solver's file ("Erdos16VariantDogfood.Q" gave "erdos 16 variant dogfood"),
    not what the constant means, and matched every memo entry mentioning Erdős (2026-12-02)."""
    parts = [goal.get("goal", "")]
    for c in goal.get("local_constants", []):
        parts.append(name_words(c.get("name", "").rpartition(".")[2]))
        parts.append(c.get("doc", ""))
    return " ".join(p for p in parts if p)
