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
"""
import asyncio
import json
import os
import re
import time
import urllib.parse
import urllib.request

HEADER = re.compile(r"\A\s*/-(.*?)-/", re.S)
TOKEN = re.compile(r"`([^`\s]+)`")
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
        self._work: tuple[tuple, dict[str, dict]] = ((), {})
        self._index: tuple[float, list[dict]] = (0, [])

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
            if not m or "formal-conjectures" not in m.group(1):
                continue
            body = re.sub(r"/-.*?-/|--[^\n]*", "", text[m.end():], flags=re.S)
            entry = {"file": os.path.relpath(path, root), "sorry_free": not SORRY.search(body)}
            if (log := LOG.search(m.group(1))):
                entry["log"] = log.group(1)
            # the statement is named in the first paragraph; later ones are the proof plan, whose
            # lemma names (`exists_push`) linked Mathlib's `Vector.exists_push` to this file
            # (dogfood/log/2026-12-16-erdos83-ak.md friction 10)
            for t in TOKEN.findall(m.group(1).strip().split("\n\n")[0]):
                if ("." in t or "_" in t) and not t.startswith(("AquiferMemo", "dogfood/")):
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
    async def local_imports(self, rows: list[dict]) -> list[str]:
        """Add `local_imports` to indexed proof files: the modules of the same repository they
        import, with the first line of each one's module doc. plby's Erdős 83 proof imports
        `ErdosProblems.Erdos83.DualLayers`, the general Ahlswede–Khachatrian tools the
        `ahlswede_khachatrian` statement needed (dogfood/log/2026-12-16-erdos83-ak.md friction 2)."""
        if not self.live:
            return []
        cache, now, dirty, errors = self._cache(), time.time(), False, []

        async def text(repo: str, path: str) -> str | None:
            nonlocal dirty
            key = f"file:{repo}:{path}"
            c = cache.get(key)
            if not c or now - c["at"] > CACHE_DAYS * 86400:
                t = await self._fetch(repo, path)
                if t is None:
                    return None
                # keep the header only: imports and the module doc
                c = cache[key] = {"at": now, "head": t[:6000]}
                dirty = True
            return c["head"]

        for r in rows:
            m = BLOB_URL.match(r.get("url") or "")
            if not m:
                continue
            repo, path = m.group(1), m.group(2)
            head = await text(repo, path)
            if head is None:
                errors.append(f"could not read {path} in {repo}")
                continue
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
        if dirty:
            self._save(cache)
        return errors

    async def _fetch(self, repo: str, path: str) -> str | None:
        try:
            proc = await asyncio.create_subprocess_exec(
                "gh", "api", "-H", "Accept: application/vnd.github.raw", f"repos/{repo}/contents/{path}",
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
                r = await self._gh(q)
                if isinstance(r, str) and RATE_LIMITED.search(r) and await self._wait_reset():
                    r = await self._gh(q)  # primary quota spent: waited for its reset
                for wait in RETRY_WAITS:  # secondary limit
                    if not (isinstance(r, str) and RATE_LIMITED.search(r)):
                        break
                    await asyncio.sleep(wait)
                    r = await self._gh(q)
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
    errors = errors + up_errors + pal_errors
    for s in r["statements"]:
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
        if isinstance(name, str) and (p := [{"url": e["url"], "theorem": t} for e in palomar
                                            for t in e["theorem_names"]
                                            if prior_art.query_for(t) == prior_art.query_for(name)]):
            s["palomar"] = p  # registered under the statement's own name
    info: dict = {}
    repos = prior_art.repos(source)
    if repos:
        if detail:  # the short form names the repositories only (ADR 0031 decision 2)
            errors += await prior_art.local_imports(repos)
        info["repos"] = repos
    if up_date:
        info["upstream"] = (f"formal_proof attributes on {UPSTREAM_REPO} main, {up_date}; "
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
    if date:
        info["code_search"] = (f"gh search code <name without namespace> (and <the docstring's authors "
                               f"in CamelCase>), .lean files, {date}")
    if errors:
        info["errors"] = errors
    if info:
        info["note"] = "links only, not checked by Aquifer; a hit may restate the statement without proving it"
        r["prior_art"] = info
    return r
