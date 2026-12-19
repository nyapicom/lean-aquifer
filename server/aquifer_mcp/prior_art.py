"""Prior art for a problem (ADR 0024 B, ADR 0027): where a Lean proof of a statement already is.

Three sources, all links only (no proof text is stored, invariant 8; nothing here is checked by
Aquifer):

- work files: `dogfood/*.lean` whose header says which formal-conjectures statement they restate
  ("Statement from formal-conjectures (…), `Erdos50.erdos_50_singular`"). `search(source=…)`
  returned such statements as `unproven` and did not lead to the work file
  (dogfood/log/2026-12-02-erdos36-haugland.md, 2026-12-03-erdos50-singular.md friction 1).
- an index of public repositories laid out by problem number (`ingest/prior_art_sync.py` writes
  `prior-art.ndjson`: one row per repository and problem).
- GitHub code search for the statement's name (`gh search code`), cached. It was run by hand
  before each problem (`gh search code "erdos_<N>"`, dogfood/README.md rule 6).
- the `formal_proof` attributes of the statement's file on formal-conjectures' main branch,
  cached for a day. The served version is older: Erdős 81 `variants.split` was linked upstream to
  a Palomar entry a week after it (dogfood/log/2026-12-11-erdos81-split.md, Finish friction 1).
- the Palomar registry's search API (entries whose title, abstract, theorem names or repository
  mention the Erdős problem), cached for a day. Erdős 81 `variants.split` was registered there
  under other names (`ErdosPaperIII.theorem_1_1`) and was missed until Finish, and the 82
  submission scanned 2143 entries by hand (dogfood/log/2026-12-11-erdos82-upper.md, 投稿).
- open pull requests on formal-conjectures that change the statement's file (`gh search prs`,
  then the PR's files), with the `formal_proof` links they add, cached for a day; and, with
  details, what the linked proof files import (other repositories through their
  `lake-manifest.json`) and how large they are. Erdős 89 `grid_upper_bound` had an open PR
  (#9504) linking a bridge to google-deepmind/formal-papers' `Nat.exists_sumTwoSqCount_le`,
  stated under other names, and both were found by hand in Finish
  (dogfood/log/2026-12-16-erdos89-grid.md, friction P1).
- GitHub code search for the papers a statement cites (arXiv number or title), keeping `.lean`
  files and formal-papers' literature-links sidecars (which declarations prove or state the
  paper's results), and, with details, which statements' names, authors or arXiv numbers the
  indexed proofs' files mention (dogfood/log/2026-12-16-erdos90-lattice.md, friction P1).
"""
import asyncio
import json
import os
import re
import time
import urllib.parse
import urllib.request

from .source_context import parse as parse_decls

HEADER = re.compile(r"\A\s*/-(.*?)-/", re.S)
FC_IMPORT = re.compile(r"^import\s+FormalConjectures\.ErdosProblems\.«?(\d+)»?", re.M)
# `` `Erdos50.erdos_50_singular` `` or `` `Erdos91.erdos_91.variants.five : UniqueMinimizer 5` ``
TOKEN = re.compile(r"`(?:(?:theorem|lemma|problem)\s+)?([A-Za-z_][\w.']*)(?:\s*:[^`]*)?`")
TYPE_OF_REF = re.compile(r"\btype_of%\s+@?([A-Za-z_][\w.']*)")
SORRY = re.compile(r"\bsorry\b")
LOG = re.compile(r"(dogfood/log/[\w.-]+\.md)")
# the statements themselves, not proofs of them
STATEMENT_REPOS = {"google-deepmind/formal-conjectures"}
CACHE_DAYS = 7
MAX_LIVE = 10  # GitHub allows 10 code searches a minute (a spent quota is waited for)
# a rate-limited search (HTTP 429, also GitHub's secondary limit on concurrent searches) passed
# after asking again (dogfood/log/2026-12-10-erdos70-erdos-rado.md friction 2): wait and retry
RATE_LIMITED = re.compile(r"\b429\b|rate limit", re.I)
RETRY_WAITS = (3.0, 10.0)
# the retries above still failed when the quota of 10 a minute was used up by the previous
# problem (dogfood/log/2026-12-11-erdos78-nonconstructive.md friction 1): when GitHub says the
# quota is spent, wait for its reset (`gh api rate_limit`, which does not count) up to this long
MAX_RESET_WAIT = 65.0
UPSTREAM_REPO = "google-deepmind/formal-conjectures"
UPSTREAM_DAYS = 1
# `@[category research solved, formal_proof using lean4 at "url"] theorem erdos_81.variants.split`
ATTR_DECL = re.compile(r"@\[((?:[^\[\]]|\[[^\]]*\])*)\]\s*(?:(?:private|protected|noncomputable)\s+)*"
                       r"(?:theorem|lemma|def|abbrev)\s+([^\s:({\[]+)", re.S)
FORMAL_PROOF = re.compile(r"formal_proof\s+using\s+(\S+)\s+at\s+\"([^\"]+)\"")
PALOMAR_API = "https://data.palomar-registry.org/api/v1/results"
PALOMAR_DAYS = 1
PALOMAR_PAGES = 3  # 25 entries a page
# the search ANDs words loosely (`erdos_82` also returned an Erdős 291 entry): keep entries that
# name the problem. `Erdős #81`, `Erdős Problem 81`, `erdos81_eventual`, `Erdos61.erdos_61.…`
ERDOS_SOURCE = re.compile(r"^erdos:(\d+)$")
BLOB_URL = re.compile(r"^https://github\.com/([^/]+/[^/]+)/blob/[^/]+/(.+\.lean)$")
IMPORT = re.compile(r"^import\s+([\w.«»]+)", re.M)
MODULE_DOC = re.compile(r"/-!\s*(.*?)(?:\n\s*\n|-/)", re.S)
LIBRARY_ROOTS = {"Mathlib", "Std", "Lean", "Batteries", "Init", "Aesop", "Qq", "Plausible", "ProofWidgets",
                 "FormalConjectures", "LeanSearchClient", "ImportGraph"}
MAX_LOCAL_IMPORTS = 6
# open PRs changing a statement's file: the search is loose (`ErdosProblems/89` also returned the
# PRs for 441 and 449), so each candidate's files are read
MAX_PR_CANDIDATES = 6
# the size of an indexed proof's own directory and its largest files: whether to skip a statement
# depends on what the proof of a weaker one needed (plby's Erdős 88: 106 files, 4.7 MB, `Esseen`,
# 27 `Gaussian*` files; dogfood/log/2026-12-16-erdos89-grid.md, Plan friction 1)
MAX_LARGEST = 10
MIN_GROUP = 3
MAX_PROOF_FILES = 4
MAX_PROOF_IMPORTS = 4
# packages every Mathlib project has: the others are what a linked proof brings
COMMON_PACKAGES = {"mathlib", "plausible", "LeanSearchClient", "importGraph", "proofwidgets", "aesop", "Qq",
                   "batteries", "Cli", "formal_conjectures", "FormalConjectures"}
BLOB_REF_URL = re.compile(r"^https://github\.com/([^/]+/[^/]+)/blob/([^/]+)/([^#?]+\.lean)")
TREE_URL = re.compile(r"^https://github\.com/([^/]+/[^/]+)/tree/[^/]+/(.+?)/?$")
CAMEL = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z][a-z]*|[a-z]+")  # `AKSGraph` -> `AKS`
# a statement named after a result (`ahlswede_khachatrian`) is proved elsewhere under the result's
# name (joshlf/pnp `AhlswedeKhachatrian97CompleteIntersect.lean`, `ak97_complete_intersect`), not
# the statement's (dogfood/log/2026-12-16-erdos83-ak.md friction 1): the docstring's names of
# people ("of Ahlswede and Khachatrian", "Erdős–Ko–Rado") are searched as `AhlswedeKhachatrian`
SURNAME = r"[A-ZÀ-Þ][a-zß-ÿőűłńśźżčřšž]+"
PEOPLE = re.compile(SURNAME + r"(?:(?:\s+and\s+|\s*[–—-]\s*)" + SURNAME + r")+")
MAX_ALIASES = 2
ASCII = str.maketrans("őöóòôűüúùûéèêëáàâäåíìîïñçłńśźżčřšž", "ooooouuuuueeeeaaaaaiiiinclnszzcrsz")


def aliases(doc: str | None) -> list[str]:
    """CamelCase names of the people a docstring names a result after: `AhlswedeKhachatrian`."""
    out: list[str] = []
    for m in PEOPLE.finditer(doc or ""):
        names = re.findall(SURNAME, m.group(0))
        a = "".join(n.translate(ASCII).capitalize() for n in names if n != "and")
        if a not in out:
            out.append(a)
    return out[:MAX_ALIASES]


# A proof of a statement may be named after the paper, not the statement: formal-papers states
# Landau's bound as `Nat.exists_sumTwoSqCount_le`, and an Erdős 90 lemma was looked for in
# formal-papers by Sawin's arXiv number by hand (dogfood/log/2026-12-16-erdos89-grid.md P1,
# 2026-12-16-erdos90-lattice.md P1). The papers a statement cites (arXiv numbers, titles; the file's
# references it cites by tag `[GuKa15]` or by its first author's name) are searched as phrases;
# `.lean` files and literature-links sidecars (`annotations/…/<Module>.jsonl`, formal-papers: which
# declarations state, prove or conjecture a cited result) are kept
ARXIV = re.compile(r"(?:arxiv\.org/(?:abs|pdf)/|arXiv:\s*)(\d{4}\.\d{4,5})", re.I)
MD_TITLE = re.compile(r"\[\*([^*\]]+)\*\]")
REF_TAG = re.compile(r"^\[([^\]]+)\](?!\()\s*")
MIN_TITLE_WORDS = 4
MAX_PAPER_HITS = 5  # paths per repository
MAX_ANN_NAMES = 3
SCAN_FILES = 60  # files of an indexed proof's directory read for the statement's names
SCAN_CONCURRENCY = 8
SNIPPETS = 2


def clean_title(t: str) -> str:
    return " ".join(re.sub(r"[$\\*_{}]", "", t).split()).rstrip(".")


def ascii_fold(s: str) -> str:
    return s.translate(ASCII).casefold()


def module_references(text: str) -> list[dict]:
    """The reference list of a file's module docs: `- [Er46] Erdős, Paul. On sets of … . Amer. …`
    -> {tag, author (first author's surname), title, arxiv}. Items without a title or arXiv number
    (`[erdosproblems.com/89](…)`) are dropped."""
    items: list[list[str]] = []
    for block in re.findall(r"/-!(.*?)-/", text, re.S):
        cur = None
        for line in block.splitlines():
            if (m := re.match(r"^\s*[-*]\s+(.*)$", line)):
                cur = [m.group(1)]
                items.append(cur)
            elif cur is not None and line[:1] in (" ", "\t") and line.strip():
                cur.append(line.strip())
            else:
                cur = None
    out = []
    for parts in items:
        t = " ".join(parts)
        tag = None
        if (m := REF_TAG.match(t)):
            tag, t = m.group(1), t[m.end():]
        ref = paper_of(t)
        if ref:
            out.append(ref | ({"tag": tag} if tag else {}))
    return out


def paper_of(t: str) -> dict | None:
    arxiv = ARXIV.findall(t)
    title = None
    if (m := MD_TITLE.search(t)):
        title = clean_title(m.group(1))
    else:  # `Surname, Given. Title. Journal`: split at a period after a lowercase letter (not `T. F.`)
        seg = re.split(r"(?<=[a-zß-ÿ)\]])\.\s+", t)
        if len(seg) >= 3 and len(clean_title(seg[1]).split()) >= MIN_TITLE_WORDS:
            title = clean_title(seg[1])
    if not arxiv and not title:
        return None
    head = re.split(r"[,\[]", t, 1)[0].strip()
    words = re.findall(SURNAME, head)
    out: dict = {"arxiv": arxiv[0]} if arxiv else {}
    if title:
        out["title"] = title
    if words:
        out["author"] = words[-1]
    return out


def statement_papers(doc: str | None, refs: list[dict]) -> list[dict]:
    """The papers a statement's docstring cites: arXiv numbers and `[*titles*]` in it, and the
    file's references it names by tag or by first author. Deduplicated by arXiv number or title."""
    doc = doc or ""
    found = []
    for m in re.finditer(r"\[\*([^*\]]+)\*\](?:\(([^)]*)\))?", doc):  # `[*Title*](https://arxiv.org/abs/…)`
        found.append({"title": clean_title(m.group(1))} | ({"arxiv": a[0]} if (a := ARXIV.findall(m.group(2) or "")) else {}))
    found += [{"arxiv": a} for a in ARXIV.findall(doc)]
    words = {ascii_fold(w) for w in re.findall(r"[^\W\d_]+", doc)}
    for r in refs:
        if (r.get("tag") and f"[{r['tag']}]" in doc) or (r.get("author") and ascii_fold(r["author"]) in words):
            found.append({k: v for k, v in r.items() if k != "tag"})
    out: list[dict] = []
    for p in found:
        same = next((q for q in out if (p.get("arxiv") and p.get("arxiv") == q.get("arxiv"))
                     or (p.get("title") and ascii_fold(p["title"]) == ascii_fold(q.get("title") or ""))), None)
        if same:
            for k, v in p.items():
                same.setdefault(k, v)
        else:
            out.append(dict(p))
    return out


def paper_query(p: dict) -> str:
    return f'"{p["arxiv"]}"' if p.get("arxiv") else f'"{p["title"]}"'


def paper_label(p: dict) -> str:
    if p.get("arxiv"):
        return f"arXiv:{p['arxiv']}"
    t = p["title"]
    return (p.get("author", "") + ", " if p.get("author") else "") + (t if len(t) <= 60 else t[:59] + "…")


def annotation_matches(text: str, p: dict) -> dict | None:
    """From a literature-links sidecar: the module and, by role, the declarations whose cited
    subject is the paper (by arXiv number or title)."""
    title = ascii_fold(p.get("title") or "")
    module, roles = None, {}
    for line in text.splitlines():
        try:
            d = json.loads(line)
        except ValueError:
            continue
        for s in d.get("subject") or []:
            blob = json.dumps(s, ensure_ascii=False)
            c = s.get("citation") or {}
            if not ((p.get("arxiv") and p["arxiv"] in blob)
                    or (title and ascii_fold(clean_title(c.get("title") or "")) == title)):
                continue
            for o in d.get("object") or []:
                loc = o.get("location") or {}
                module = module or loc.get("module")
                if loc.get("declaration"):
                    names = roles.setdefault(s.get("role") or "cites", [])
                    if loc["declaration"] not in names:
                        names.append(loc["declaration"])
                else:
                    roles.setdefault(s.get("role") or "cites", [])
    return {"module": module, "roles": roles} if module else None


def statement_terms(name: str, papers: list[dict]) -> list[str]:
    """What a proof of the statement under another file's names may still carry: the statement's
    last name component, its CamelCase form, the cited papers' first authors and arXiv numbers."""
    tail = name.rsplit(".", 1)[-1]
    out = [tail]
    camel = "".join(w[:1].upper() + w[1:] for w in tail.split("_") if w)
    if camel != tail:
        out.append(camel)
    for p in papers:
        for t in (p.get("author"), p.get("arxiv")):
            if t and t not in out:
                out.append(t)
    return out


def term_pattern(t: str) -> re.Pattern:
    if re.fullmatch(r"\d{4}\.\d{4,5}", t):
        return re.compile(re.escape(t))
    if "_" in t or t[:1].islower():
        return re.compile(r"(?<![\w.'])" + re.escape(t) + r"(?![\w'])")
    if t[:1].isupper() and not re.search(r"[A-Z]", t[1:]):  # a surname: any case, diacritics folded
        return re.compile(re.escape(ascii_fold(t)), re.I)
    return re.compile(re.escape(t))  # CamelCase: also a prefix (`SawinLatticeReductionAux`)


def palomar_mentions(n: str) -> re.Pattern:
    return re.compile(r"(?i)(?:erd(?:o|ő|ö|ö)s[\s_#.-]*(?:problems?[\s#.]*)?(?:no\.?\s*)?#?|erdos_?)"
                      + n + r"(?!\d)")


def palomar_url(e: dict) -> str:
    return f"https://palomar-registry.org/entry.html?id={e['id']}&version={e.get('version', 1)}"


def upstream_path(module: str) -> str | None:
    """`FormalConjectures.ErdosProblems.«81»` -> `FormalConjectures/ErdosProblems/81.lean`."""
    if not module.startswith("FormalConjectures."):
        return None
    return module.replace("«", "").replace("»", "").replace(".", "/") + ".lean"


def patch_new_side(patch: str) -> str:
    """The new side of a unified diff (context and added lines), hunks separated by a blank line."""
    out = []
    for line in (patch or "").splitlines():
        if line.startswith("@@"):
            out.append("")
        elif line.startswith((" ", "+")) and not line.startswith("+++"):
            out.append(line[1:])
    return "\n".join(out)


def kb(n: int) -> str:
    return f"{round(n / 1024)}k"


def tree_summary(blobs: list[dict]) -> dict:
    """`.lean` files of a directory (path, size) -> their count, size, the largest files' names and
    the groups of names sharing a first word (`Gaussian`: 27)."""
    lean = [b for b in blobs if b.get("path", "").endswith(".lean")]
    lean.sort(key=lambda b: -int(b.get("size") or 0))
    out: dict = {"lean_files": len(lean), "size": kb(sum(int(b.get("size") or 0) for b in lean))}
    out["largest"] = [f"{b['path'].rsplit('/', 1)[-1][:-5]} {kb(int(b.get('size') or 0))}" for b in lean[:MAX_LARGEST]]
    groups: dict[str, int] = {}
    for b in lean:
        w = CAMEL.match(b["path"].rsplit("/", 1)[-1])
        if w:
            groups[w.group(0)] = groups.get(w.group(0), 0) + 1
    if (g := {k: v for k, v in sorted(groups.items(), key=lambda x: -x[1]) if v >= MIN_GROUP}):
        out["name_groups"] = g
    return out


def formal_proofs(text: str) -> dict[str, list[dict]]:
    """Declaration name -> its `formal_proof` links, from a formal-conjectures file."""
    out: dict[str, list[dict]] = {}
    for m in ATTR_DECL.finditer(text):
        links = [{"using": u, "url": url} for u, url in FORMAL_PROOF.findall(m.group(1))]
        if links:
            out.setdefault(m.group(2), []).extend(links)
    return out


class PriorArt:
    def __init__(self) -> None:
        self.work_dir: str | None = None
        self.index_path: str | None = None
        self.cache_path: str | None = None
        self.live = False  # code search only with a cache (setup)
        # (corpus, module) -> the module's file, for its references (set by the server)
        self.module_file = None
        self._work: tuple[tuple, dict[str, dict]] = ((), {})
        self._index: tuple[float, list[dict]] = (0, [])
        self._dirty = False

    # -- work files -------------------------------------------------------------------------
    def work(self) -> dict[str, dict]:
        """Statement token (a full name or its tail) -> the work file restating it."""
        if not self.work_dir or not os.path.isdir(self.work_dir):
            return {}
        files = sorted(f for f in os.listdir(self.work_dir) if f.endswith(".lean"))
        stamp = tuple((f, os.stat(os.path.join(self.work_dir, f)).st_mtime_ns) for f in files)
        if stamp == self._work[0]:
            return self._work[1]
        out: dict[str, dict] = {}
        root = os.path.dirname(os.path.abspath(self.work_dir))
        for f in files:
            path = os.path.join(self.work_dir, f)
            with open(path, encoding="utf-8") as fh:
                text = fh.read()
            m = HEADER.match(text)
            has_fc_header = bool(m and "formal-conjectures" in m.group(1))
            body = re.sub(r"/-.*?-/|--[^\n]*", "", text[m.end():] if m else text, flags=re.S)
            # Files formatted with `import FormalConjectures.ErdosProblems.«N»` and a leading
            # `/- ... -/` header or `/-! ... -/` module doc (e.g. Erdos329Lower.lean,
            # Erdos156Ruzsa.lean, Erdos158IsSidon.lean, Erdos158IsSidonLog.lean) may name the
            # upstream statement via `type_of% @Erdos...` or in their first doc paragraph.
            fc_imp = FC_IMPORT.search(text)
            mod_refs: list[str] = []
            if fc_imp:
                n = fc_imp.group(1)
                docs = [md.group(1)] if (md := MODULE_DOC.search(text)) else []
                if m and not m.group(1).startswith("!"):
                    docs.append(re.split(r"\n\s*\n", m.group(1).strip(), maxsplit=1)[0])
                for doc in docs:
                    for t in TOKEN.findall(doc):
                        if t.startswith(f"Erdos{n}."):
                            mod_refs.append(t)
                        elif t == f"erdos_{n}" or t.startswith((f"erdos_{n}.", f"erdos_{n}_")):
                            mod_refs.append(f"Erdos{n}.{t}")
                        elif t.startswith(("variants.", "variant.", "parts.")):
                            mod_refs.append(f"Erdos{n}.erdos_{n}.{t}")
            type_refs = ([t for t in TYPE_OF_REF.findall(body)
                          if "." in t and not t.startswith("AquiferMemo.")]
                         if (has_fc_header or "FormalConjectures" in body or fc_imp) else [])
            if not has_fc_header and not type_refs and not mod_refs:
                continue
            entry = {"file": os.path.relpath(path, root), "sorry_free": not SORRY.search(body)}
            if m and (log := LOG.search(m.group(1))):
                entry["log"] = log.group(1)
            elif (log := LOG.search(text[:2000])):
                entry["log"] = log.group(1)
            if has_fc_header:
                # the statement is named in the first paragraph; later ones are the proof plan, whose
                # lemma names (`exists_push`) linked Mathlib's `Vector.exists_push` to this file
                # (dogfood/log/2026-12-16-erdos83-ak.md friction 10)
                for t in TOKEN.findall(m.group(1).strip().split("\n\n")[0]):
                    if ("." in t or "_" in t) and not t.startswith(("AquiferMemo", "dogfood/")):
                        out.setdefault(t, entry)
            for t in type_refs:
                out.setdefault(t, entry)
            for t in mod_refs:
                out.setdefault(t, entry)
        self._work = (stamp, out)
        return out

    def work_proof(self, name: str) -> dict | None:
        w = self.work()
        if name in w:
            return w[name]
        for t, e in w.items():
            if name.endswith("." + t):
                return e
        return None

    # -- repository index ---------------------------------------------------------------------
    def repos(self, source: str) -> list[dict]:
        p = self.index_path
        if not p or not os.path.exists(p):
            return []
        mtime = os.stat(p).st_mtime
        if mtime != self._index[0]:
            with open(p, encoding="utf-8") as f:
                rows = [json.loads(line) for line in f if line.startswith("{")]
            self._index = (mtime, rows)
        return [{k: v for k, v in r.items() if k not in ("problem", "path")} for r in self._index[1]
                if r.get("problem") == source]

    # -- the indexed proofs' own modules -----------------------------------------------------
    async def local_imports(self, rows: list[dict], terms: dict[str, list[str]] | None = None) -> list[str]:
        """Add `local_imports` to indexed proof files: the modules of the same repository they
        import, with the first line of each one's module doc. plby's Erdős 83 proof imports
        `ErdosProblems.Erdos83.DualLayers`, the general Ahlswede–Khachatrian tools the
        `ahlswede_khachatrian` statement needed (dogfood/log/2026-12-16-erdos83-ak.md friction 2).
        With `terms` (statement -> names to look for), add `mentions` (`scan`)."""
        if not self.live:
            return []
        cache, errors = self._cache(), []

        async def text(repo: str, path: str) -> str | None:
            c = await self._file(cache, repo, path)
            return c["head"] if c else None

        async def tree(r: dict, repo: str, path: str, main: str | None = None) -> None:
            t = await self._tree(cache, repo, path)
            if t:
                r["tree"] = {"dir": path} | t
            if terms:
                files = ([main] if main else []) + [f"{path}/{p}" for p, _ in sorted(
                    (cache.get(f"tree:{repo}:{path}") or {}).get("lean") or [], key=lambda x: -x[1])]
                await self.scan(cache, r, repo, path, files, terms, errors)

        for r in rows:
            if (m := TREE_URL.match(r.get("url") or "")):
                await tree(r, m.group(1), m.group(2))
                continue
            m = BLOB_URL.match(r.get("url") or "")
            if not m:
                continue
            repo, path = m.group(1), m.group(2)
            head = await text(repo, path)
            if head is None:
                errors.append(f"could not read {path} in {repo}")
                continue
            f = cache[f"file:{repo}:{path}"]
            r["lines"], r["bytes"] = f["lines"], f["bytes"]
            # `Erdos88.lean` and its directory `Erdos88/`
            await tree(r, repo, path[:-len(".lean")], path)
            mods = [i for i in IMPORT.findall(head) if i.split(".")[0] not in LIBRARY_ROOTS]
            if not mods:
                continue
            # `src/latest/ErdosProblems/Erdos83.lean` holds module `ErdosProblems.Erdos83`: the root
            root = path[:-len(".lean")]
            first = mods[0].split(".")[0]
            k = root.find(first + "/")
            root = root[:k] if k >= 0 else ""
            out = []
            for mod in mods[:MAX_LOCAL_IMPORTS]:
                mp = root + mod.replace(".", "/") + ".lean"
                h = await text(repo, mp)
                entry = {"module": mod, "url": f"https://github.com/{repo}/blob/HEAD/{mp}"}
                if h and (d := MODULE_DOC.search(h)):
                    entry["doc"] = " ".join(d.group(1).split())[:240]
                out.append(entry)
            r["local_imports"] = out
            if len(mods) > MAX_LOCAL_IMPORTS:
                r["more_local_imports"] = len(mods) - MAX_LOCAL_IMPORTS
        if self._dirty:
            self._save(cache)
            self._dirty = False
        return errors

    async def scan(self, cache: dict, r: dict, repo: str, dir_: str, files: list[str],
                   terms: dict[str, list[str]], errors: list[str]) -> None:
        """`mentions` on an indexed proof: for each statement, the lines of the proof's files (its
        main file and directory, largest first, up to SCAN_FILES) naming it, its CamelCase form,
        its papers' first authors or arXiv numbers. Whether plby's `Erdos90b` contained Sawin's
        Lemma 2 under other names was settled by reading `GeometricCore` by hand
        (dogfood/log/2026-12-16-erdos90-lattice.md P1). Terms in the directory's path (`Erdos`
        in `ErdosProblems/Erdos90b`) say nothing and are dropped. Cached for CACHE_DAYS."""
        here = ascii_fold(dir_)
        want = {s: [t for t in ts if ascii_fold(t) not in here] for s, ts in terms.items()}
        want = {s: ts for s, ts in want.items() if ts}
        if not want:
            return
        all_terms = sorted({t for ts in want.values() for t in ts})
        key = f"scan:{repo}:{dir_}:" + "|".join(all_terms)
        c = cache.get(key)
        if not c or time.time() - c["at"] > CACHE_DAYS * 86400:
            todo = files[:SCAN_FILES]
            sem = asyncio.Semaphore(SCAN_CONCURRENCY)

            async def get(p: str) -> str | None:
                async with sem:
                    return await self._fetch(repo, p)

            texts = await asyncio.gather(*(get(p) for p in todo))
            pats = {t: term_pattern(t) for t in all_terms}
            hits: dict[str, list[str]] = {t: [] for t in all_terms}
            read = 0
            for p, text in zip(todo, texts):
                if text is None:
                    continue
                read += 1
                short = p[len(dir_) + 1:] if p.startswith(dir_ + "/") else p.rsplit("/", 1)[-1]
                for i, line in enumerate(text.splitlines(), 1):
                    for t, pat in pats.items():
                        if len(hits[t]) < SNIPPETS and (pat.search(line) or pat.search(ascii_fold(line))):
                            hits[t].append(f"{short}:{i}: {' '.join(line.split())[:120]}")
            if read < len(todo):
                errors.append(f"could not read {len(todo) - read} files under {dir_} in {repo}")
            c = cache[key] = {"at": time.time(), "hits": hits, "read": read, "files": len(files)}
            self._dirty = True
        files_note = f"{c['read']} of {c['files']} .lean files" if c["read"] < c["files"] else f"{c['read']} .lean files"
        out: dict = {}
        for s, ts in want.items():
            found = {t: c["hits"][t] for t in ts if c["hits"].get(t)}
            # no mention: the proof does not state this under its name, authors or paper (it may
            # still prove it under other names: read `tree`)
            out[s] = found or f"none of {', '.join(ts)} in {files_note}"
        r["mentions"] = out

    async def _on_default_branch(self, cache: dict, repo: str, path: str) -> bool:
        key = f"head:{repo}:{path}"
        c = cache.get(key)
        if not c or time.time() - c["at"] > CACHE_DAYS * 86400:
            if f"file:{repo}:{path}" in cache:
                return True
            c = cache[key] = {"at": time.time(), "exists": await self._fetch(repo, path) is not None}
            self._dirty = True
        return c["exists"]

    async def _file(self, cache: dict, repo: str, path: str, ref: str | None = None) -> dict | None:
        """A file's header (imports, module doc), lines and bytes, cached for CACHE_DAYS (a file at a
        commit for good)."""
        key = f"file:{repo}:{path}" + (f"@{ref}" if ref else "")
        c = cache.get(key)
        if not c or "lines" not in c or (not ref and time.time() - c["at"] > CACHE_DAYS * 86400):
            t = await self._fetch(repo, path, ref)
            if t is None:
                return None
            # keep the header only: imports and the module doc
            c = cache[key] = {"at": time.time(), "head": t[:6000], "lines": t.count("\n") + (not t.endswith("\n")),
                              "bytes": len(t.encode())}
            self._dirty = True
        return c

    async def _tree(self, cache: dict, repo: str, path: str) -> dict | None:
        """The `.lean` files under a directory (recursive): count, size, largest, name groups."""
        key = f"tree:{repo}:{path}"
        c = cache.get(key)
        if not c or "lean" not in c or time.time() - c["at"] > CACHE_DAYS * 86400:
            r = await self._run(["gh", "api", f"repos/{repo}/git/trees/HEAD:{path}?recursive=1"])
            try:
                d = json.loads(r) if r is not None else None
            except ValueError:
                d = None
            blobs = [b for b in (d or {}).get("tree") or [] if b.get("type") == "blob"] if isinstance(d, dict) else []
            c = cache[key] = {"at": time.time(), "lean": [[b["path"], int(b.get("size") or 0)] for b in blobs
                                                          if b.get("path", "").endswith(".lean")]}
            self._dirty = True
        return tree_summary([{"path": p, "size": n} for p, n in c["lean"]]) if c["lean"] else None

    @staticmethod
    async def _run(args: list[str], timeout: float = 20) -> str | None:
        try:
            proc = await asyncio.create_subprocess_exec(
                *args, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
            out, _ = await asyncio.wait_for(proc.communicate(), timeout)
        except (OSError, asyncio.TimeoutError):
            return None
        return out.decode(errors="replace") if proc.returncode == 0 else None

    async def _fetch(self, repo: str, path: str, ref: str | None = None) -> str | None:
        url = f"repos/{repo}/contents/{path}" + (f"?ref={ref}" if ref and ref != "HEAD" else "")
        try:
            proc = await asyncio.create_subprocess_exec(
                "gh", "api", "-H", "Accept: application/vnd.github.raw", url,
                stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
            out, _ = await asyncio.wait_for(proc.communicate(), 20)
        except (OSError, asyncio.TimeoutError):
            return None
        return out.decode(errors="replace") if proc.returncode == 0 else None

    # -- upstream formal_proof attributes ----------------------------------------------------
    async def _fetch_upstream(self, path: str) -> str | None:
        try:
            proc = await asyncio.create_subprocess_exec(
                "gh", "api", "-H", "Accept: application/vnd.github.raw",
                f"repos/{UPSTREAM_REPO}/contents/{path}",
                stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
            out, _ = await asyncio.wait_for(proc.communicate(), 20)
        except (OSError, asyncio.TimeoutError):
            return None
        return out.decode(errors="replace") if proc.returncode == 0 else None

    async def upstream(self, modules: list[str]) -> tuple[dict[str, list[dict]], str | None, list[str]]:
        """Declaration name -> `formal_proof` links on upstream main, the fetch date, errors."""
        if not self.live:
            return {}, None, []
        cache = self._cache()
        now = time.time()
        out: dict[str, list[dict]] = {}
        oldest, errors, dirty = None, [], False
        for path in sorted({p for m in modules if (p := upstream_path(m))}):
            key = "upstream:" + path
            c = cache.get(key)
            if not c or now - c["at"] > UPSTREAM_DAYS * 86400:
                text = await self._fetch_upstream(path)
                if text is None:
                    errors.append(f"could not read {path} on {UPSTREAM_REPO} main")
                else:
                    c = cache[key] = {"at": now, "proofs": formal_proofs(text)}
                    dirty = True
            if c:
                out.update(c["proofs"])
                oldest = c["at"] if oldest is None else min(oldest, c["at"])
        if dirty:
            self._save(cache)
        date = time.strftime("%Y-%m-%d", time.localtime(oldest)) if oldest else None
        return out, date, errors

    # -- open upstream pull requests ------------------------------------------------------------
    async def _pr_candidates(self, q: str) -> list[dict] | None:
        r = await self._run(["gh", "search", "prs", "--repo", UPSTREAM_REPO, "--state", "open", q,
                             "--json", "number,title,url,createdAt", "--limit", str(MAX_PR_CANDIDATES)])
        try:
            return json.loads(r) if r is not None else None
        except ValueError:
            return None

    async def _pr_files(self, number: int) -> list[dict] | None:
        r = await self._run(["gh", "api", f"repos/{UPSTREAM_REPO}/pulls/{number}/files?per_page=100"])
        try:
            return json.loads(r) if r is not None else None
        except ValueError:
            return None

    async def upstream_prs(self, modules: list[str]) -> tuple[list[dict], list[str]]:
        """Open pull requests on formal-conjectures changing the statements' files, with the
        `formal_proof` links they add (declaration -> links), cached for a day."""
        if not self.live:
            return [], []
        cache, out, errors, dirty = self._cache(), [], [], False
        for path in sorted({p for m in modules if (p := upstream_path(m))}):
            key = "prs:" + path
            c = cache.get(key)
            if not c or time.time() - c["at"] > UPSTREAM_DAYS * 86400:
                q = path.removeprefix("FormalConjectures/").removesuffix(".lean")  # `ErdosProblems/89`
                cands = await self._pr_candidates(q)
                if cands is None:
                    errors.append(f"could not search open pull requests on {UPSTREAM_REPO} ({q})")
                    continue
                prs = []
                for pr in cands:
                    files = await self._pr_files(pr["number"])
                    if files is None:
                        errors.append(f"could not read the files of {UPSTREAM_REPO}#{pr['number']}")
                        continue
                    f = next((f for f in files if f.get("filename") == path), None)
                    if f is None:
                        continue
                    prs.append({"number": pr["number"], "title": pr.get("title"), "url": pr.get("url"),
                                "created": (pr.get("createdAt") or "")[:10], "file": path,
                                "links": formal_proofs(patch_new_side(f.get("patch") or ""))})
                if errors:
                    continue
                c = cache[key] = {"at": time.time(), "prs": prs}
                dirty = True
            out += c["prs"]
        if dirty:
            self._save(cache)
        return out, errors

    # -- linked proof files -----------------------------------------------------------------------
    async def _manifest(self, cache: dict, repo: str, path: str, ref: str) -> list[dict]:
        """The direct packages (not Mathlib's) of the `lake-manifest.json` nearest to a file."""
        parts = path.split("/")[:-1]
        for i in range(len(parts), -1, -1):
            mp = "/".join(parts[:i] + ["lake-manifest.json"])
            key = f"manifest:{repo}:{mp}@{ref}"
            c = cache.get(key)
            if not c or (ref == "HEAD" and time.time() - c["at"] > CACHE_DAYS * 86400):
                t = await self._fetch(repo, mp, ref)
                pk = None
                if t is not None:
                    try:
                        pk = [{"name": x.get("name"), "url": x.get("url"), "rev": x.get("rev")}
                              for x in json.loads(t).get("packages") or []
                              if not x.get("inherited") and x.get("name") not in COMMON_PACKAGES]
                    except (ValueError, AttributeError):
                        pk = None
                c = cache[key] = {"at": time.time(), "packages": pk}
                self._dirty = True
            if c["packages"] is not None:
                return c["packages"]
        return []

    async def proof_files(self, urls: list[str]) -> tuple[dict[str, dict], list[str]]:
        """Linked proof files (GitHub blob links): lines, bytes, the module doc, and the modules they
        import from other packages, with those files' sizes and titles. A bridge may be short and
        rest on a large library (formal-papers' `LandauSieve`, 1085 lines)."""
        if not self.live:
            return {}, []
        cache, out, errors = self._cache(), {}, []
        for url in urls:
            m = BLOB_REF_URL.match(url)
            if not m or len(out) >= MAX_PROOF_FILES:
                continue
            repo, ref, path = m.groups()
            base = f"https://github.com/{repo}/blob/{ref}/{path}"
            if base in out:
                continue
            f = await self._file(cache, repo, path, ref)
            if f is None:
                errors.append(f"could not read {path} in {repo} at {ref}")
                continue
            info: dict = {"lines": f["lines"], "bytes": f["bytes"]}
            if (d := re.search(r"/-!\s*(.*?)-/", f["head"], re.S)):
                info["doc"] = " ".join(d.group(1).split())[:700]
            mods = [i for i in IMPORT.findall(f["head"]) if i.split(".")[0] not in LIBRARY_ROOTS]
            packages = await self._manifest(cache, repo, path, ref) if mods else []
            if packages:
                info["packages"] = [p["url"] for p in packages]
            imports = []
            for mod in mods[:MAX_PROOF_IMPORTS]:
                entry: dict = {"module": mod}
                root = mod.split(".")[0]
                pkg = next((p for p in packages if (p.get("name") or "").strip("«»").lower() == root.lower()), None)
                pm = re.match(r"https://github\.com/([^/]+/[^/.]+)", (pkg or {}).get("url") or "")
                if pm:
                    prepo, prev, mp = pm.group(1), pkg.get("rev") or "HEAD", mod.replace(".", "/") + ".lean"
                    entry["url"] = f"https://github.com/{prepo}/blob/{prev}/{mp}"
                    if (g := await self._file(cache, prepo, mp, prev)):
                        entry["lines"] = g["lines"]
                        if (d := MODULE_DOC.search(g["head"])):
                            entry["doc"] = " ".join(d.group(1).split())[:200]
                        # formal-papers deleted `LandauSieve` from main after the bridge pinned it
                        # (658b2fb, "Filter unused PaperLib modules"): code search, which reads the
                        # default branch only, cannot find it, and a new proof must pin the old rev
                        if prev != "HEAD" and not await self._on_default_branch(cache, prepo, mp):
                            entry["on_default_branch"] = False
                imports.append(entry)
            if imports:
                info["imports"] = imports
                if len(mods) > MAX_PROOF_IMPORTS:
                    info["more_imports"] = len(mods) - MAX_PROOF_IMPORTS
            out[base] = info
        if self._dirty:
            self._save(cache)
            self._dirty = False
        return out, errors

    # -- Palomar registry ------------------------------------------------------------------------
    @staticmethod
    def _get_json(url: str) -> dict | str:
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "aquifer-prior-art"})
            with urllib.request.urlopen(req, timeout=20) as f:
                return json.loads(f.read())
        except Exception as exc:  # network, HTTP, JSON
            return f"{type(exc).__name__}: {exc}"[:200]

    async def _palomar_query(self, q: str) -> list[dict] | str:
        out, cursor = [], None
        for _ in range(PALOMAR_PAGES):
            params = {"q": q} | ({"cursor": cursor} if cursor else {})
            d = await asyncio.to_thread(self._get_json, PALOMAR_API + "?" + urllib.parse.urlencode(params))
            if isinstance(d, str):
                return d
            out += d.get("entries") or []
            if not (cursor := d.get("next")):
                break
        return out

    async def palomar(self, source: str) -> tuple[list[dict], str | None, list[str]]:
        """Registered Palomar entries naming the problem (newest version), the fetch date, errors."""
        m = ERDOS_SOURCE.match(source)
        if not self.live or not m:
            return [], None, []
        n = m.group(1)
        cache = self._cache()
        key = "palomar:" + source
        c = cache.get(key)
        errors: list[str] = []
        if not c or time.time() - c["at"] > PALOMAR_DAYS * 86400:
            found: dict[str, dict] = {}
            for q in (f"Erdős {n}", f"Erdos{n}"):  # the search tokenizes `Erdos61` and `Erdős 61` differently
                r = await self._palomar_query(q)
                if isinstance(r, str):
                    errors.append(f"Palomar registry search ({q}): {r}")
                    continue
                for e in r:
                    found.setdefault(e["id"], e)
            if not errors:
                mention = palomar_mentions(n)
                rows = []
                for e in found.values():
                    names = (e.get("formalization") or {}).get("theorem_names") or []
                    if not mention.search(json.dumps(e, ensure_ascii=False)):
                        continue
                    rows.append({"id": e["id"], "version": e.get("version"), "url": palomar_url(e),
                                 "title": e.get("title"), "theorem_names": names,
                                 "repository": (e.get("source") or {}).get("repository"),
                                 "trust": (e.get("trust") or {}).get("level")})
                rows.sort(key=lambda x: x["id"])
                c = cache[key] = {"at": time.time(), "entries": rows}
                self._save(cache)
        if not c:
            return [], None, errors
        return c["entries"], time.strftime("%Y-%m-%d", time.localtime(c["at"])), errors

    # -- code search ---------------------------------------------------------------------------
    def _cache(self) -> dict:
        if self.cache_path and os.path.exists(self.cache_path):
            try:
                with open(self.cache_path, encoding="utf-8") as f:
                    return json.load(f)
            except (OSError, ValueError):
                return {}
        return {}

    def _save(self, cache: dict) -> None:
        if self.cache_path:
            tmp = self.cache_path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(cache, f, ensure_ascii=False)
            os.replace(tmp, self.cache_path)

    @staticmethod
    def query_for(name: str) -> str:
        """`Erdos50.erdos_50_singular` -> `erdos_50_singular`: other repositories keep the
        statement's name but rarely formal-conjectures' namespace."""
        head, _, tail = name.partition(".")
        return tail if tail and head[:1].isupper() else name

    async def _gh(self, q: str) -> dict[str, list[str]] | str:
        # not `--language lean`: GitHub did not count joshlf/pnp's `.lean` files as Lean and the
        # filter dropped its proof (2026-12-16-erdos83-ak.md friction 1); keep `.lean` paths here
        try:
            proc = await asyncio.create_subprocess_exec(
                "gh", "search", "code", q, "--json", "repository,path,textMatches",
                "--limit", "50", stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
            out, err = await asyncio.wait_for(proc.communicate(), 20)
        except (OSError, asyncio.TimeoutError) as exc:
            return f"gh search code failed: {exc}"
        if proc.returncode != 0:
            return "gh search code failed: " + err.decode(errors="replace").strip()[:200]
        # the search matches prefixes (`erdos_50` finds `erdos_500`): keep files whose matched
        # fragment has the name as a whole word
        # fragment has the name as a whole word. A CamelCase alias of people's names is a prefix of
        # identifiers (`AhlswedeKhachatrian97CompleteIntersect`, `section AhlswedeKhachatrianSubTwo`)
        # and may match the file name only
        alias = "_" not in q and "." not in q and q[:1].isupper()
        word = re.compile(r"(?<![\w.'])" + re.escape(q) + ("" if alias else r"(?![\w'])"))
        hits: dict[str, list[str]] = {}
        for h in json.loads(out or b"[]"):
            repo = h["repository"]["nameWithOwner"]
            if repo in STATEMENT_REPOS or not h["path"].endswith(".lean") or not (
                    any(word.search(t.get("fragment", "")) for t in h.get("textMatches") or [])
                    or (alias and q in h["path"])):
                continue
            paths = hits.setdefault(repo, [])
            if len(paths) < 5:
                paths.append(h["path"])
        return hits

    async def _rate(self) -> tuple[int, float] | None:
        """(remaining code searches, reset time) from `gh api rate_limit`, or None."""
        try:
            proc = await asyncio.create_subprocess_exec(
                "gh", "api", "rate_limit", "--jq", ".resources.code_search",
                stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
            out, _ = await asyncio.wait_for(proc.communicate(), 10)
            d = json.loads(out)
            return int(d["remaining"]), float(d["reset"])
        except (OSError, asyncio.TimeoutError, ValueError, KeyError, TypeError):
            return None

    async def _wait_reset(self) -> bool:
        """Sleep until the code search quota resets if it is spent and resets soon."""
        rate = await self._rate()
        if rate is None or rate[0] > 0:
            return False
        wait = rate[1] - time.time() + 1
        if wait > MAX_RESET_WAIT:
            return False
        await asyncio.sleep(max(wait, 0))
        return True

    async def _retrying(self, run, q: str):
        r = await run(q)
        if isinstance(r, str) and RATE_LIMITED.search(r) and await self._wait_reset():
            r = await run(q)  # primary quota spent: waited for its reset
        for wait in RETRY_WAITS:  # secondary limit
            if not (isinstance(r, str) and RATE_LIMITED.search(r)):
                break
            await asyncio.sleep(wait)
            r = await run(q)
        return r

    # -- papers a statement cites ------------------------------------------------------------
    async def _gh_paper(self, q: str) -> list[list[str]] | str:
        """[repository, path] of `.lean` files and literature-links sidecars quoting `q`."""
        try:
            proc = await asyncio.create_subprocess_exec(
                "gh", "search", "code", q, "--json", "repository,path", "--limit", "100",
                stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
            out, err = await asyncio.wait_for(proc.communicate(), 20)
        except (OSError, asyncio.TimeoutError) as exc:
            return f"gh search code failed: {exc}"
        if proc.returncode != 0:
            return "gh search code failed: " + err.decode(errors="replace").strip()[:200]
        keep = []
        for h in json.loads(out or b"[]"):
            repo, path = h["repository"]["nameWithOwner"], h["path"]
            # copies of formal-conjectures' statements quote its references too
            if repo in STATEMENT_REPOS or "FormalConjectures" in path:
                continue
            if path.endswith(".lean") or (path.startswith("annotations/") and path.endswith(".jsonl")):
                keep.append([repo, path])
        return keep

    async def papers(self, papers: list[dict]) -> tuple[dict[str, dict], list[str], str | None]:
        """Paper label -> {"lean": {repository: paths}, "formal_papers": [{module, url, roles}]}
        (GitHub code search for the arXiv number or the title; cached for CACHE_DAYS), errors,
        the oldest search date used."""
        if not self.live or not papers:
            return {}, [], None
        cache, errors, out, oldest, live = self._cache(), [], {}, None, 0
        for p in papers:
            q = paper_query(p)
            key = "paper:" + q
            c = cache.get(key)
            if not c or time.time() - c["at"] > CACHE_DAYS * 86400:
                if live >= MAX_LIVE:
                    errors.append(f"{q} not searched (rate limit); ask again in a minute")
                    continue
                live += 1
                r = await self._retrying(self._gh_paper, q)
                if isinstance(r, str):
                    errors.append(f"{q}: {r}")
                    continue
                lean: dict[str, list[str]] = {}
                anns = []
                for repo, path in r:
                    if path.endswith(".jsonl"):
                        text = await self._fetch(repo, path)
                        m = annotation_matches(text or "", p)
                        if m:
                            mp = m["module"].replace(".", "/") + ".lean"
                            anns.append({"module": m["module"], "url": f"https://github.com/{repo}/blob/HEAD/{mp}",
                                         "repo": repo, "roles": m["roles"]})
                    elif len(paths := lean.setdefault(repo, [])) < MAX_PAPER_HITS:
                        paths.append(path)
                c = cache[key] = {"at": time.time(), "lean": lean, "annotations": anns}
                self._dirty = True
            out[paper_label(p)] = {"query": q, "lean": c["lean"], "annotations": c["annotations"]}
            oldest = c["at"] if oldest is None else min(oldest, c["at"])
        if self._dirty:
            self._save(cache)
            self._dirty = False
        return out, errors, (time.strftime("%Y-%m-%d", time.localtime(oldest)) if oldest else None)

    async def code_search(self, names: list[str]) -> tuple[dict[str, dict], list[str], str | None]:
        """Name -> {repository: up to 5 paths} (cached for CACHE_DAYS), errors, and the oldest search date used."""
        if not self.live:
            return {}, [], None
        cache = self._cache()
        now = time.time()
        todo = []
        for n in names:
            q = self.query_for(n)
            c = cache.get(q)
            if not c or now - c["at"] > CACHE_DAYS * 86400:
                todo.append(q)
        errors = []
        if todo:
            limited = 0
            for q in todo[:MAX_LIVE]:  # one at a time: concurrent searches hit the secondary limit
                r = await self._retrying(self._gh, q)
                if not isinstance(r, str):
                    cache[q] = {"at": now, "hits": r}
                elif RATE_LIMITED.search(r):
                    limited += 1
                else:
                    errors.append(r)
            if limited:
                errors.append(f"GitHub rate limit (HTTP 429) for {limited} names after "
                              f"{len(RETRY_WAITS)} retries; ask again in a minute"
                              + (" (older cached results are shown)" if any(cache.get(q) for q in todo) else ""))
            if len(todo) > MAX_LIVE:
                errors.append(f"{len(todo) - MAX_LIVE} names not searched (rate limit); ask again in a minute")
            self._save(cache)
        out, oldest = {}, None
        for n in names:
            c = cache.get(self.query_for(n))
            if c:
                out[n] = c["hits"]
                oldest = c["at"] if oldest is None else min(oldest, c["at"])
        date = time.strftime("%Y-%m-%d", time.localtime(oldest)) if oldest else None
        return out, errors, date


prior_art = PriorArt()


def cited_papers(rows: list[dict]) -> dict[str, list[dict]]:
    """Statement name -> the papers it cites, for the rows of the problem's own file (the first
    row's module), with the full docstrings and the reference list of that file."""
    if not rows or not prior_art.module_file:
        return {}
    first = rows[0]
    path = prior_art.module_file(first.get("corpus"), first.get("module"))
    if not path or not os.path.exists(path):
        return {}
    with open(path, encoding="utf-8") as f:
        text = f.read()
    refs = module_references(text)
    decls = parse_decls(text)
    out = {}
    for s in rows:
        name = s.get("name")
        if s.get("module") != first.get("module") or not isinstance(name, str):
            continue
        d = next((d for d in decls if name == d["name"] or name.endswith("." + d["name"])), None)
        if (ps := statement_papers((d or {}).get("doc") or s.get("doc"), refs)):
            out[name] = ps
    return out


def paper_entry(label: str, f: dict, statements: list[str], detail: bool) -> dict:
    """A searched paper: what cites it. Briefly the number of files; with details the paths and,
    from literature-links sidecars, the module and its declarations by role (the last ones of a
    long list: a file's general lemmas come first)."""
    e: dict = {"paper": label, "statements": statements}
    n = sum(len(v) for v in f["lean"].values()) + len(f["annotations"])
    if not detail:
        return e | {"files": n}
    e["lean"] = f["lean"]
    anns = []
    for a in f["annotations"]:
        x: dict = {"module": a["module"], "url": a["url"]}
        for role, names in a["roles"].items():
            if role in ("proves", "states", "conjectures"):
                x[role] = names if len(names) <= MAX_ANN_NAMES else {"count": len(names), "last": names[-MAX_ANN_NAMES:]}
            else:  # `defines`, `exposition`: the count
                x[role] = len(names)
        anns.append(x)
    if anns:
        e["formal_papers"] = anns
    if not n:
        e["none"] = "no .lean file or literature-links sidecar quotes it"
    return e


def mark_work(obj):
    """Add `work_proof` (the work file restating that statement) to every result naming one."""
    if isinstance(obj, dict):
        for v in obj.values():
            mark_work(v)
        name = obj.get("name")
        if isinstance(name, str) and "work_proof" not in obj and (w := prior_art.work_proof(name)):
            obj["work_proof"] = w
    elif isinstance(obj, list):
        for v in obj:
            mark_work(v)
    return obj


async def attach(r: dict, source: str, detail: bool = True) -> dict:
    """`search(source=…)`: each statement row gets `public_proofs` (code search hits: repository ->
    paths), and the
    response gets `prior_art` (indexed repositories for the problem, the search date)."""
    if not r.get("ok") or not isinstance(r.get("statements"), list):
        return r
    names = [s["name"] for s in r["statements"] if isinstance(s.get("name"), str)]
    people = {s["name"]: aliases(s.get("doc")) for s in r["statements"] if isinstance(s.get("name"), str)}
    hits, errors, date = await prior_art.code_search(
        names + [a for v in people.values() for a in v if a not in names])
    modules = [s["module"] for s in r["statements"] if isinstance(s.get("module"), str)]
    links, up_date, up_errors = await prior_art.upstream(modules)
    palomar, pal_date, pal_errors = await prior_art.palomar(source)
    prs, pr_errors = await prior_art.upstream_prs(modules)
    cited = cited_papers(r["statements"])
    uniq: list[dict] = []
    for ps in cited.values():
        uniq += [p for p in ps if paper_label(p) not in {paper_label(q) for q in uniq}]
    found, paper_errors, paper_date = await prior_art.papers(uniq)
    errors = errors + up_errors + pal_errors + pr_errors + paper_errors
    for s in r["statements"]:
        by_paper = {}
        for p in cited.get(s.get("name"), []):
            f = found.get(paper_label(p)) or {}
            files = {k: list(v) for k, v in f.get("lean", {}).items()}
            for a in f.get("annotations", []):
                files.setdefault(a["repo"], []).append(a["url"].split("/blob/HEAD/", 1)[-1])
            if files:
                by_paper[paper_label(p)] = files
        if by_paper:
            # files citing the statement's paper: a proof may be named after the paper's results
            s["public_proofs_by_paper"] = by_paper
        if hits.get(s.get("name")):
            s["public_proofs"] = hits[s["name"]]
        if (by := {a: hits[a] for a in people.get(s.get("name"), []) if hits.get(a)}):
            # files naming the result after its authors: may prove it under other names and definitions
            s["public_proofs_by_authors"] = by
        name = s.get("name")
        if isinstance(name, str) and (u := next((v for k, v in links.items()
                                                 if name == k or name.endswith("." + k)), None)):
            # attached upstream after the served version (or already in it)
            s["upstream_formal_proof"] = u
        if isinstance(name, str) and (p := [{"pr": pr["number"]} | link for pr in prs
                                            for k, v in pr["links"].items()
                                            if name == k or name.endswith("." + k) for link in v]):
            s["upstream_pr"] = p  # an open PR links a proof: one exists, maybe under other names
        if isinstance(name, str) and (p := [{"url": e["url"], "theorem": t} for e in palomar
                                            for t in e["theorem_names"]
                                            if prior_art.query_for(t) == prior_art.query_for(name)]):
            s["palomar"] = p  # registered under the statement's own name
    info: dict = {}
    repos = prior_art.repos(source)
    if repos:
        if detail:  # the short form names the repositories only (ADR 0031 decision 2)
            own = r["statements"][0].get("module")
            terms = {s["name"].rsplit(".", 1)[-1]: statement_terms(s["name"], cited.get(s["name"], []))
                     for s in r["statements"] if isinstance(s.get("name"), str) and s.get("module") == own}
            errors += await prior_art.local_imports(repos, terms)
        info["repos"] = repos
    if prs:
        info["upstream_prs"] = [{k: pr[k] for k in ("number", "title", "url", "created")}
                                | {"links": sorted(pr["links"])} for pr in prs]
    if detail:
        urls = [x["url"] for s in r["statements"]
                for x in (s.get("upstream_pr") or []) + (s.get("upstream_formal_proof") or [])
                if isinstance(x, dict) and isinstance(x.get("url"), str)]
        files, f_errors = await prior_art.proof_files(urls)
        errors += f_errors
        if files:
            # how large a linked proof is and what it rests on: link it, or skip the statement
            info["proof_files"] = files
    if up_date:
        info["upstream"] = (f"formal_proof attributes on {UPSTREAM_REPO} main, {up_date}, and open pull "
                            "requests changing the statement's file (upstream_prs, a row's upstream_pr); "
                            "a link there means a proof exists (do not post it again)")
    if pal_date:
        # entries registered under other names (a paper's `theorem_1_1`) are only found by reading
        # the titles: Erdős 81 `variants.split` is "Linear-Error Clique Partitions of Split Graphs"
        info["palomar"] = {"entries": [{k: v for k, v in e.items() if k != "theorem_names"}
                                       | {"theorems": e["theorem_names"][:4]}
                                       | ({"more_theorems": len(e["theorem_names"]) - 4}
                                          if len(e["theorem_names"]) > 4 else {})
                                       for e in palomar],
                           "searched": f"Palomar registry entries naming the problem, {pal_date}; "
                                       "read the titles: a result can be registered under other "
                                       "theorem names"}
    if paper_date:
        info["papers"] = {"found": [paper_entry(label, f, [n.rsplit(".", 1)[-1] for n, ps in cited.items()
                                                           if label in {paper_label(p) for p in ps}], detail)
                                    for label, f in found.items()],
                          "searched": f"gh search code \"<arXiv number or title>\" of the papers each statement "
                                      f"cites (its docstring, and the file's references it names), .lean files "
                                      f"and literature-links sidecars (formal-papers), {paper_date}"}
    if date:
        info["code_search"] = (f"gh search code <name without namespace> (and <the docstring's authors "
                               f"in CamelCase>), .lean files, {date}")
    if errors:
        info["errors"] = errors
    if info:
        info["note"] = "links only, not checked by Aquifer; a hit may restate the statement without proving it"
        r["prior_art"] = info
    return r
