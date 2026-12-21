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
import json
import math
import re
import sqlite3
import threading
import unicodedata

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


class NLIndex:
    def __init__(self, denied_sources: set[str] | None = None, summaries: dict | None = None,
                 mathlib: bool = False):
        self.denied = set(denied_sources or [])
        # also index Mathlib's docstrings (dogfooding 2026-12-01: Mathlib's incenter–excenter lemma
        # was not found by a query naming it, because Mathlib was not indexed)
        self.mathlib = mathlib
        # AI-written descriptions by statement name: a summary string, or a dict with "summary",
        # "uses" and "names" (retrieval aids, not verified; ADR 0014)
        self.summaries = dict(summaries or {})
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

    def _build_db(self, docs: list[dict]) -> sqlite3.Connection:
        db = sqlite3.connect(":memory:")
        db.execute("CREATE VIRTUAL TABLE nl USING fts5(name UNINDEXED, raw UNINDEXED, words, summary, uses, doc, "
                   "dep_docs, module_doc, type, tokenize='porter unicode61 remove_diacritics 2')")
        # identifiers, numbers and symbols of the name and type (formulas in a query)
        db.execute("CREATE VIRTUAL TABLE sym USING fts5(name UNINDEXED, tokens)")
        db.execute("CREATE VIRTUAL TABLE nm USING fts5(name UNINDEXED, words, type_words, "
                   "tokenize='porter unicode61 remove_diacritics 2')")
        db.execute("CREATE VIRTUAL TABLE nl_vocab USING fts5vocab(nl, row)")
        for d in docs:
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
            db.execute("INSERT INTO nl VALUES (?,?,?,?,?,?,?,?,?)",
                       (d["name"], json.dumps({k: d.get(k) for k in (
                           "name", "id", "corpus", "module", "role", "status", "trust", "axioms",
                           "sources", "type", "doc", "module_doc")} | {"summary": summary}),
                        words, summary, uses, spell_greek(d.get("doc") or ""),
                        spell_greek("\n".join(d.get("dep_docs") or [])), spell_greek(d.get("module_doc") or ""),
                        d.get("type") or d.get("type_words") or ""))
            if d.get("type_words") and not d.get("doc"):
                nw = name_words(d["name"])
                db.execute("INSERT INTO nm VALUES (?,?,?)",
                           (d["name"], f"{nw} {name_gloss(nw)}", d["type_words"]))
            db.execute("INSERT INTO sym VALUES (?,?)", (d["name"], sym_terms(
                d.get("sym_name", d["name"]) + " " + (d.get("type") or d.get("sym_type") or ""))))
        db.commit()
        return db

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

    async def ensure_served(self, lean) -> tuple[list[dict], sqlite3.Connection]:
        """Load the served-statements catalog (`nl_page`, without Mathlib's 230k declarations) for
        target exploration and category-scoped search. Reuses the full index when already built."""
        async with self.lock:
            version = self.served_version if lean is None else await lean.refresh()
            if self.served_docs is None or self.served_db is None or (lean is not None and self.served_version != version):
                docs = hide_denied(await self.fetch(lean), self.denied)
                db = self._build_db(docs)
                if self.served_db is not None and self.served_db is not self.db:
                    self.served_db.close()
                self.served_docs = docs
                self.served_db = db
                self.served_version = version
                self.memo_modules = {d["name"]: d.get("module") or "" for d in docs if d.get("corpus") == "memo"}
            return self.served_docs, self.served_db

    async def build(self, lean, version=None) -> None:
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
        if not self.mathlib and reuse_served_db is not None:
            if self.db is not None and self.db is not reuse_served_db:
                self.db.close()
            self.db = reuse_served_db
            self.served_docs = served_docs
            self.served_version = version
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
        self.memo_modules = {d["name"]: d.get("module") or "" for d in served_docs if d.get("corpus") == "memo"}

    def memo_coverage(self, memo: list[str], q: str, db=None,
                      refs: list[str] | None = None) -> tuple[dict[str, float], float]:
        """IDF-weighted query coverage in `[0, 1]` for each memo entry whose own text
        (`MEMO_COLUMNS`) matches at least `MEMO_MIN_TERMS` distinct terms of `q`, together with
        the maximum coverage seen across `memo` and `refs`."""
        if not memo or not q:
            return {}, 0.0
        conn = self.db if db is None else db
        n_docs = conn.execute("SELECT max(rowid) FROM nl").fetchone()[0] or 1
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
            for (name,) in conn.execute(f"SELECT name FROM nl WHERE nl MATCH ? AND name IN ({marks})",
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
                # an index loaded directly (`load`, benchmarks) has no server to compare with
                version = self.version if lean is None else await lean.refresh()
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
                f"SELECT name FROM nl WHERE nl MATCH ? ORDER BY bm25(nl, 0, 0, {w}), name LIMIT ?",
                (q, max(depth, PHRASE_AMONG, MEMO_POOL)))]
            for r, name in enumerate(word_ranked[:depth]):
                scores[name] = scores.get(name, 0) + WORD_WEIGHT / (RRF_K + r + 1)
        nm_ranked: list[str] = []
        if q and NAME_WEIGHT and not scoped:
            nm_ranked = [name for (name,) in db.execute(
                "SELECT name FROM nm WHERE nm MATCH ? ORDER BY bm25(nm, 0, 2.0, 2.0), name LIMIT ?",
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
                    f"SELECT name FROM nl WHERE nl MATCH ? AND name IN ({marks}) "
                    f"ORDER BY bm25(nl, 0, 0, {w}), name",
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
            among = f" AND name IN ({', '.join('?' * len(words))})" if words else ""
            for r, (name,) in enumerate(db.execute(
                    f"SELECT name FROM nl WHERE nl MATCH ?{among} ORDER BY bm25(nl, 0, 0, {w}), name LIMIT ?",
                    (f"{MEMO_COLUMNS} : ({pq})", *words, depth))):
                scores[name] = scores.get(name, 0) + PHRASE_WEIGHT / (RRF_K + r + 1)
        if pq and nm_ranked and not scoped:
            # undocumented Mathlib theorems get the same phrase boost among their own top matches,
            # keeping `nm_ranked` order so full-query matches stay ahead of short partial names
            top_nm = nm_ranked[:PHRASE_AMONG]
            marks = ", ".join("?" * len(top_nm))
            matched = {name for (name,) in db.execute(
                f"SELECT name FROM nm WHERE nm MATCH ? AND name IN ({marks})",
                (f"words : ({pq})", *top_nm))}
            for r, name in enumerate([n for n in top_nm if n in matched][:depth]):
                scores[name] = scores.get(name, 0) + PHRASE_WEIGHT / (RRF_K + r + 1)
        sq = " OR ".join(sorted(set(sym_terms(query).split()))) if "symbols" in parts else ""
        if sq:
            weight = SYM_WEIGHT * (1 + FORMULA_BOOST * formula_share(query))
            for r, (name,) in enumerate(db.execute(
                    "SELECT name FROM sym WHERE sym MATCH ? ORDER BY rank, name LIMIT ?", (sq, depth))):
                scores[name] = scores.get(name, 0) + weight / (RRF_K + r + 1)
        out = []
        cats = categories or {}
        ext = external_proofs or {}
        want_cat = None if not category or category == "all" else category
        for name in sorted(scores, key=lambda n: (-scores[n], n)):
            (raw,) = db.execute("SELECT raw FROM nl WHERE name = ?", (name,)).fetchone()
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
        return await self.describe_mathlib(lean, out, proved_only)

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
