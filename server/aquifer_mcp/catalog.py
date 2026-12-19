"""Read-only external lemma catalog search and listing (ADR 0033, Layer 1).

Loads `external-catalog.ndjson` (produced by `ingest/external_catalog_sync.py` from Apache-2.0 / MIT
repositories, with `sorry`, `axiom`, and `@[megatheorem*]` excluded) into an independent in-memory
SQLite FTS5 index so that:
- external lemmas never pollute BM25 IDF or rankings of verified `AquiferMemo` / `Mathlib` results,
- `search(query=..., proved_only=True)` keeps `results` strictly proved-only while surfacing up to 3
  strong external hits in `external_catalog`,
- `search(source="catalog")` and `search(source="catalog:<topic_or_repo>")` browse the catalog, and
- updates to `external-catalog.ndjson` reload automatically by mtime without restarting Lean.
"""
from __future__ import annotations

import json
import os
import re
import sqlite3

from .nl import (
    FORMULA_BOOST,
    PHRASE_WEIGHT,
    RRF_K,
    SYM_WEIGHT,
    WORD_WEIGHT,
    fold,
    formula_share,
    fts_query,
    name_gloss,
    name_words,
    phrase_query,
    snippet,
    spell_greek,
    sym_terms,
)

# Column weights for (words, doc, module_doc, type, topic)
CATALOG_WEIGHTS = (3.0, 4.0, 1.0, 0.75, 1.5)
CATALOG_MIN_TERMS = 2
CATALOG_POOL = 80
CATALOG_OWN_COLUMNS = "{words doc type}"
WITNESS_RE = re.compile(r"(?:^|_)(?:witness|sharpness|counterexample|attainment)(?:_|$)", re.I)


def _truncate(text: str | None, n: int) -> str:
    s = " ".join((text or "").split())
    return s if len(s) <= n else s[: n - 1].rstrip() + "…"


class CatalogIndex:
    def __init__(self, path: str | None = None) -> None:
        self.path: str | None = path
        self._mtime: float = -1.0
        self._db: sqlite3.Connection | None = None
        self._docs: list[dict] = []

    def configure(self, path: str | None) -> None:
        new_path = os.path.abspath(path) if path else None
        if new_path != self.path:
            self.path = new_path
            self._mtime = -1.0
            if self._db is not None:
                self._db.close()
                self._db = None
            self._docs = []

    def _build_db(self, docs: list[dict]) -> sqlite3.Connection:
        db = sqlite3.connect(":memory:")
        db.execute(
            "CREATE VIRTUAL TABLE cat USING fts5("
            "id UNINDEXED, raw UNINDEXED, words, doc, module_doc, type, topic, "
            "tokenize='porter unicode61 remove_diacritics 2')"
        )
        db.execute("CREATE VIRTUAL TABLE cat_sym USING fts5(id UNINDEXED, tokens)")
        for d in docs:
            cid = d["id"]
            nw = name_words(d["name"])
            mw = name_words(d.get("module") or "")
            words = f"{nw} {name_gloss(nw)} {mw}".strip()
            db.execute(
                "INSERT INTO cat VALUES (?,?,?,?,?,?,?)",
                (
                    cid,
                    json.dumps(d, ensure_ascii=False),
                    words,
                    spell_greek(d.get("doc") or ""),
                    spell_greek(d.get("module_doc") or ""),
                    d.get("type") or "",
                    d.get("topic") or "",
                ),
            )
            db.execute(
                "INSERT INTO cat_sym VALUES (?,?)",
                (cid, sym_terms(d["name"] + " " + (d.get("type") or ""))),
            )
        db.commit()
        return db

    def load(self, docs: list[dict]) -> None:
        """Load documents directly (used in unit tests)."""
        if self._db is not None:
            self._db.close()
        self._docs = list(docs)
        self._db = self._build_db(self._docs) if self._docs else None
        self._mtime = 0.0

    def _ensure_loaded(self) -> sqlite3.Connection | None:
        if not self.path:
            return self._db
        if not os.path.exists(self.path):
            if self._db is not None:
                self._db.close()
                self._db = None
            self._docs = []
            self._mtime = -1.0
            return None
        mtime = os.stat(self.path).st_mtime
        if self._db is not None and mtime == self._mtime:
            return self._db
        docs: list[dict] = []
        with open(self.path, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line.startswith("{"):
                    try:
                        docs.append(json.loads(line))
                    except ValueError:
                        continue
        if self._db is not None:
            self._db.close()
        self._docs = docs
        self._db = self._build_db(docs) if docs else None
        self._mtime = mtime
        return self._db

    def _fetch_candidates(self, db: sqlite3.Connection, ids: list[str]) -> dict[str, tuple[str, str, str, dict]]:
        if not ids:
            return {}
        marks = ", ".join("?" * len(ids))
        out: dict[str, tuple[str, str, str, dict]] = {}
        for cid, words, doc, ty, raw in db.execute(
            f"SELECT id, words, doc, type, raw FROM cat WHERE id IN ({marks})", ids
        ):
            out[cid] = (words or "", doc or "", ty or "", json.loads(raw))
        return out

    @staticmethod
    def _term_match_count(words: str, doc: str, ty: str, query_terms: list[str]) -> int:
        # Stem-tolerant prefix check (4+ chars) on folded own-text matches FTS5 porter discipline
        # while avoiding N separate SQLite MATCH scans per query.
        hay = fold(f"{words} {doc} {ty}")
        toks = set(re.findall(r"[a-z0-9]+", hay))
        hits = 0
        for raw_t in query_terms:
            t = raw_t.strip('"').lower()
            if not t:
                continue
            if t in toks or (len(t) >= 4 and any(w.startswith(t[: max(4, len(t) - 2)]) for w in toks)):
                hits += 1
        return hits

    def search(self, query: str, limit: int = 3, topic: str | None = None,
               min_terms: int = CATALOG_MIN_TERMS) -> list[dict]:
        db = self._ensure_loaded()
        if db is None or limit < 1:
            return []
        depth = max(CATALOG_POOL, limit * 8)
        scores: dict[str, float] = {}
        q = fts_query(query)
        word_ranked: list[str] = []
        if q:
            w = ", ".join(str(x) for x in CATALOG_WEIGHTS)
            word_ranked = [
                cid
                for (cid,) in db.execute(
                    f"SELECT id FROM cat WHERE cat MATCH ? ORDER BY bm25(cat, 0, 0, {w}), id LIMIT ?",
                    (q, depth),
                )
            ]
            for r, cid in enumerate(word_ranked):
                scores[cid] = scores.get(cid, 0.0) + WORD_WEIGHT / (RRF_K + r + 1)

        pq = phrase_query(query)
        if pq and word_ranked:
            w = ", ".join(str(x) for x in CATALOG_WEIGHTS)
            top = word_ranked[: min(50, len(word_ranked))]
            marks = ", ".join("?" * len(top))
            for r, (cid,) in enumerate(
                db.execute(
                    f"SELECT id FROM cat WHERE cat MATCH ? AND id IN ({marks}) "
                    f"ORDER BY bm25(cat, 0, 0, {w}), id LIMIT ?",
                    (f"{CATALOG_OWN_COLUMNS} : ({pq})", *top, depth),
                )
            ):
                scores[cid] = scores.get(cid, 0.0) + PHRASE_WEIGHT / (RRF_K + r + 1)

        sq = " OR ".join(sorted(set(sym_terms(query).split())))
        if sq:
            weight = SYM_WEIGHT * (1 + FORMULA_BOOST * formula_share(query))
            for r, (cid,) in enumerate(
                db.execute("SELECT id FROM cat_sym WHERE cat_sym MATCH ? ORDER BY rank, id LIMIT ?", (sq, depth))
            ):
                scores[cid] = scores.get(cid, 0.0) + weight / (RRF_K + r + 1)

        if not scores:
            return []

        candidates = sorted(scores, key=lambda c: (-scores[c], c))[:depth]
        fetched = self._fetch_candidates(db, candidates)
        query_terms = q.split(" OR ") if q else []
        need_terms = (
            min(min_terms, len(query_terms))
            if (q and min_terms > 1 and formula_share(query) < 0.45)
            else 0
        )

        want_topic = topic.lower() if topic else None
        rows: list[tuple[float, dict]] = []
        for cid in candidates:
            item = fetched.get(cid)
            if not item:
                continue
            words, doc, ty, d = item
            if need_terms and self._term_match_count(words, doc, ty, query_terms) < need_terms:
                continue
            if want_topic and (d.get("topic") or "").lower() != want_topic:
                continue
            # Slight tie-break for Mathlib-only and documented entries; penalize toy witness/sharpness examples.
            bonus = (0.005 if d.get("mathlib_only") else 0.0) + (0.005 if d.get("doc") else 0.0)
            doc_low = (d.get("doc") or "").lower()
            if WITNESS_RE.search(d["name"]) or any(
                k in doc_low for k in ("sharpness counterexample", "attainment witness", "non-vacuity witness")
            ):
                bonus -= 0.04
            rows.append((scores[cid] + bonus, d))

        rows.sort(key=lambda x: (-x[0], x[1]["id"]))
        out: list[dict] = []
        for _, d in rows[:limit]:
            out.append(self._format_entry(d, detail=False))
        return out

    @staticmethod
    def _format_entry(d: dict, detail: bool = False) -> dict:
        entry = {
            "name": d["name"],
            "module": d.get("module"),
            "kind": d.get("kind"),
            "type": d.get("type") if detail else _truncate(d.get("type"), 240),
            "status": "external",
            "trust": "unverified",
            "axioms": None,
            "corpus": "catalog",
            "topic": d.get("topic"),
            "repo": d.get("repo"),
            "license": d.get("license"),
            "lean_toolchain": d.get("lean_toolchain"),
            "mathlib_only": bool(d.get("mathlib_only")),
            "url": d.get("url"),
            "about": (d.get("doc") or d.get("module_doc") or "") if detail else snippet(d, 200),
        }
        if detail:
            entry["commit"] = d.get("commit")
            entry["path"] = d.get("path")
            entry["line"] = d.get("line")
            entry["fetched_at"] = d.get("fetched_at")
        return entry

    def listing(self, source: str, limit: int = 50, name: str | None = None,
                detail: bool = False, offset: int = 0) -> dict:
        self._ensure_loaded()
        if not self._docs:
            return {"ok": True, "source": source, "total": 0, "topics": [], "repos": [],
                    "note": "external catalog not loaded (run ingest/external_catalog_sync.py)"}
        if source == "catalog":
            by_topic: dict[str, dict] = {}
            by_repo: dict[str, dict] = {}
            for d in self._docs:
                t = d.get("topic") or "Other"
                bt = by_topic.setdefault(t, {"topic": t, "count": 0, "mathlib_only": 0})
                bt["count"] += 1
                bt["mathlib_only"] += int(bool(d.get("mathlib_only")))

                r = d.get("repo") or "unknown"
                br = by_repo.setdefault(
                    r,
                    {
                        "repo": r,
                        "license": d.get("license"),
                        "lean_toolchain": d.get("lean_toolchain"),
                        "commit": (d.get("commit") or "")[:10],
                        "count": 0,
                        "mathlib_only": 0,
                    },
                )
                br["count"] += 1
                br["mathlib_only"] += int(bool(d.get("mathlib_only")))
            return {
                "ok": True,
                "source": "catalog",
                "total": len(self._docs),
                "topics": sorted(by_topic.values(), key=lambda x: (-x["count"], x["topic"])),
                "repos": sorted(by_repo.values(), key=lambda x: (-x["count"], x["repo"])),
                "hint": 'list one topic with search(source="catalog:<topic>", name=...) or search across all with search(query=...)',
            }

        target = source.removeprefix("catalog:").strip().lower()
        filtered = [
            d for d in self._docs
            if (d.get("topic") or "").lower() == target or target in (d.get("repo") or "").lower()
        ]
        if name:
            words = [w.lower() for w in name.split() if w.strip()]
            filtered = [
                d for d in filtered
                if all(
                    w in (d["name"] + " " + (d.get("module") or "") + " " + (d.get("doc") or "")).lower()
                    for w in words
                )
            ]
        total = len(filtered)
        page = filtered[offset : offset + limit]
        return {
            "ok": True,
            "source": source,
            "total": total,
            "offset": offset,
            "entries": [self._format_entry(d, detail=detail) for d in page],
        }
