"""Target exploration for proving sessions: unproven `research solved` statements in problem-number
order (`source="erdos:unproven[:<N>[..<M>]]"`) and matched against memo library topics
(`source="memo:targets[:<Topic>][:<N>[..<M>]]"`).

Built directly on the served catalog already fetched by `NLIndex.ensure_served` (`nl_page`, without
loading Mathlib's 230k declarations), plus `fc-categories.ndjson`, `fc-formal-proofs.ndjson`,
`prior-art.ndjson`, `work_proof` files and the memo topic headers (`AquiferMemo/*.lean`).
"""
from __future__ import annotations

import os
import re
import sqlite3
from typing import Any

from . import memo, nl, source_context

ERDOS_SRC = re.compile(r"^erdos:(\d+)$")
RANGE_RE = re.compile(r"^(\d+)(?:\.\.(\d+))?$")
HEADER_PREFIX = re.compile(r"^\s*memo\s+entries(?:\s+on|\s+for|\s*:)?\s*", re.I)

# Words in memo headers that are too generic to select targets on their own.
HEADER_STOP = nl.STOP | {
    "memo", "entries", "entry", "aquifer", "dogfooding", "skills", "prove", "erdos",
    "set", "sets", "finite", "number", "numbers", "real", "reals", "function", "functions",
    "problem", "problems", "theory", "bound", "bounds", "lower", "upper", "around", "them",
    "finitely", "many", "fixed", "minimum", "maximum", "small", "large", "points", "copies",
    "sequences", "general", "simple", "five", "one", "three", "no", "about", "using", "via",
    "counting", "naturals",
}
BROAD_WORDS = HEADER_STOP | {
    "graph", "graphs", "prime", "primes", "sum", "sums", "square", "squares", "two",
    "infinite", "natural", "copy", "free", "sequence", "element", "elements", "core", "ratio",
    "length", "lengths", "path", "vertex", "degree", "family", "families", "space", "measure",
    "measures", "distribution", "independent", "coordinates", "averages", "balls", "separated",
    "plane", "geometry", "phi",
    "complex", "analysis", "potential", "estimates", "estimate", "analytic", "comb",
    "distance", "distances", "inequality", "inequalities", "union", "direct", "product",
    "products", "type", "patterns", "pattern", "dimensional", "dimension",
    "continuous", "continuity", "positive", "negative", "nonnegative", "convex", "linear",
    "constant", "constants", "value", "values", "case", "cases", "class", "classes",
    "method", "methods", "criterion", "property", "properties",
}
# Any phrase containing one of these noise words is dropped (e.g. "many primes", "small primes").
PHRASE_NOISE = {
    "memo", "entries", "entry", "aquifer", "dogfooding", "skills", "prove", "erdos",
    "many", "finitely", "around", "them", "problem", "problems", "lower", "upper",
    "bound", "bounds", "fixed", "no", "small", "large", "counting", "points", "copies",
    "finite", "real", "reals",
}
LEMMA_STOP = nl.STOP | {
    "set", "sets", "finset", "nat", "real", "int", "rat", "prop", "type", "le", "lt", "ge", "gt",
    "eq", "ne", "mem", "card", "ncard", "sum", "prod", "add", "sub", "mul", "div", "pow",
    "pos", "nonneg", "zero", "one", "two", "exists", "forall", "fin", "filter", "at", "top",
    "erdos", "variants", "variant", "parts", "part", "bound", "bounds", "upper", "lower",
    "function", "functions", "number", "numbers", "finite", "infinite", "true", "false", "iff",
}


def parse_range(token: str) -> tuple[int, int | None] | None:
    m = RANGE_RE.match(token)
    if not m:
        return None
    lo = int(m.group(1))
    hi = int(m.group(2)) if m.group(2) is not None else None
    if hi is not None and hi < lo:
        return None
    return lo, hi


def parse_unproven_source(source: str) -> dict | None:
    """Parse `erdos:unproven`, `erdos:unproven:91`, `erdos:unproven:91..100`."""
    if source == "erdos:unproven":
        return {"min_num": 1, "max_num": None}
    if not source.startswith("erdos:unproven:"):
        return None
    tail = source[len("erdos:unproven:"):]
    rng = parse_range(tail)
    if rng is None:
        return {"error": f'invalid unproven source {source!r}; use "erdos:unproven", '
                         f'"erdos:unproven:<N>" or "erdos:unproven:<N>..<M>"'}
    return {"min_num": rng[0], "max_num": rng[1]}


def parse_memo_targets_source(source: str) -> dict | None:
    """Parse `memo:targets`, `memo:targets:Sidon`, `memo:targets:91`, `memo:targets:Sidon:91`,
    `memo:targets:Sidon:91..400`."""
    if source == "memo:targets":
        return {"topic": None, "min_num": None, "max_num": None}
    if not source.startswith("memo:targets:"):
        return None
    parts = source[len("memo:targets:"):].split(":")
    if len(parts) == 1 and parts[0]:
        rng = parse_range(parts[0])
        if rng is not None:
            return {"topic": None, "min_num": rng[0], "max_num": rng[1]}
        return {"topic": parts[0], "min_num": None, "max_num": None}
    if len(parts) == 2 and parts[0] and parts[1]:
        rng = parse_range(parts[1])
        if rng is not None:
            return {"topic": parts[0], "min_num": rng[0], "max_num": rng[1]}
    return {"error": f'invalid memo targets source {source!r}; use "memo:targets", '
                     f'"memo:targets:<Topic>", "memo:targets:<N>", or "memo:targets:<Topic>:<N>"'}


def erdos_num(doc: dict) -> tuple[int, str] | None:
    """Primary Erdős problem number if the document's first source is `erdos:<N>`."""
    srcs = doc.get("sources") or []
    if not srcs:
        return None
    m = ERDOS_SRC.match(srcs[0])
    return (int(m.group(1)), srcs[0]) if m else None


def short_about(doc: dict, max_chars: int = 140) -> str:
    text = " ".join((doc.get("doc") or "").split())
    if not text:
        return ""
    first = memo.SENTENCE.split(text, 1)[0]
    return first if len(first) <= max_chars else first[:max_chars - 1].rstrip() + "…"


def work_label(w: dict | None) -> str | None:
    if not isinstance(w, dict):
        return None
    return w.get("file", "work") if w.get("sorry_free") else f"{w.get('file', 'work')} (sorry)"


def sibling_summary(docs: list[dict], want_cat: str | None, categories: dict[str, str],
                    external_proofs: dict, prior_art) -> dict[str, dict[str, int]]:
    """Per module: counts of proved, external_proof, and sorry-free work_proof statements in the
    target category (so a caller sees at a glance whether sibling statements are already solved)."""
    by_mod: dict[str, dict[str, int]] = {}
    for d in docs:
        if d.get("corpus") != "formal-conjectures":
            continue
        name = d["name"]
        if want_cat and categories.get(name) != want_cat:
            continue
        mod = d.get("module")
        if not mod:
            continue
        counts = by_mod.setdefault(mod, {"proved": 0, "external_proof": 0, "work_proof": 0})
        if d.get("status") == "proved":
            counts["proved"] += 1
        elif external_proofs.get(name):
            counts["external_proof"] += 1
        else:
            w = prior_art.work_proof(name) if prior_art is not None else None
            if isinstance(w, dict) and w.get("sorry_free"):
                counts["work_proof"] += 1
    return by_mod


def _format_siblings(counts: dict[str, int] | None, own_is_worked: bool = False) -> dict[str, int] | None:
    if not counts:
        return None
    out = {}
    if counts.get("proved"):
        out["proved"] = counts["proved"]
    if counts.get("external_proof"):
        out["external_proof"] = counts["external_proof"]
    wp = counts.get("work_proof", 0) - (1 if own_is_worked else 0)
    if wp > 0:
        out["work_proof"] = wp
    return out or None


def _pack_axioms(row: dict, doc: dict, sets: list[list[str]]) -> None:
    ax = doc.get("axioms")
    if isinstance(ax, list):
        if ax not in sets:
            sets.append(ax)
        row["axioms"] = sets.index(ax)


def _name_words(s: str) -> list[str]:
    return [w for w in re.split(r"[._\s]+", s.lower()) if w]


def _matches_name_filter(doc: dict, words: list[str]) -> bool:
    if not words:
        return True
    hay = (doc.get("name", "") + " " + (doc.get("doc") or "")).lower()
    return all(w in hay for w in words)


def _row_repos(prior_art, src: str | None) -> list[str] | None:
    if not prior_art or not src:
        return None
    repos = prior_art.repos(src)
    names = list(dict.fromkeys(r["repo"] for r in repos if r.get("repo")))
    return names or None


def _build_row(doc: dict, src: str | None, sets: list[list[str]], sibs: dict[str, dict[str, int]],
               prior_art, detail: bool, work: dict | None = None,
               extra: dict[str, Any] | None = None) -> dict:
    row: dict[str, Any] = {}
    if src:
        row["source"] = src
    row["name"] = doc["name"]
    if about := short_about(doc):
        row["about"] = about
    if extra:
        row.update(extra)
    own_worked = bool(isinstance(work, dict) and work.get("sorry_free"))
    if (wlbl := work_label(work)):
        row["work_proof"] = wlbl
    if (sb := _format_siblings(sibs.get(doc.get("module") or ""), own_is_worked=own_worked)):
        row["siblings"] = sb
    if (repos := _row_repos(prior_art, src)):
        row["repos"] = repos
    if detail and doc.get("type"):
        row["type"] = " ".join(doc["type"].split())
    _pack_axioms(row, doc, sets)
    return row


def _decl_positions(corpus: str | None, module: str | None, source_roots: dict[str, str] | None,
                    cache: dict[tuple[str, str], list[str] | None]) -> list[str] | None:
    """Declaration names of `module` in file order (`source_context.parse`), cached per call."""
    if not source_roots or not corpus or not module:
        return None
    key = (corpus, module)
    if key in cache:
        return cache[key]
    root = source_roots.get(corpus)
    if not root:
        cache[key] = None
        return None
    path = os.path.join(root, *[c.strip("«»") for c in module.split(".")]) + ".lean"
    if not os.path.isfile(path):
        cache[key] = None
        return None
    with open(path, encoding="utf-8") as f:
        names = [d["name"] for d in source_context.parse(f.read())]
    cache[key] = names
    return names


def _file_pos(doc: dict, source_roots: dict[str, str] | None,
              cache: dict[tuple[str, str], list[str] | None]) -> int | None:
    """Index of `doc["name"]` in its module's source file, or None when the source is unavailable."""
    names = _decl_positions(doc.get("corpus"), doc.get("module"), source_roots, cache)
    if names is None:
        return None
    nm = doc.get("name", "")
    for i, written in enumerate(names):
        if nm == written or nm.endswith("." + written):
            return i
    return len(names)


async def unproven_listing(nl_index, lean, spec: dict, categories: dict[str, str],
                           external_proofs: dict, prior_art, source: str, limit: int,
                           offset: int = 0, name: str | None = None, detail: bool = False,
                           category: str | None = None,
                           source_roots: dict[str, str] | None = None) -> dict:
    """List unproven formal-conjectures Erdős statements in problem-number and file order."""
    if "error" in spec:
        return {"ok": False, "error": spec["error"]}
    try:
        docs, _ = await nl_index.ensure_served(lean, need_db=False)
    except TypeError:
        docs, _ = await nl_index.ensure_served(lean)
    want_cat = "research solved" if category is None else (None if category == "all" else category)
    want_words = _name_words(name or "")
    min_num, max_num = spec["min_num"], spec["max_num"]
    sibs = sibling_summary(docs, want_cat, categories, external_proofs, prior_art)

    by_num: dict[int, list[tuple[int, str, dict, dict | None, int]]] = {}
    skipped_work = 0
    for idx, d in enumerate(docs):
        if d.get("corpus") != "formal-conjectures" or d.get("status") != "unproven":
            continue
        en = erdos_num(d)
        if en is None:
            continue
        num, src = en
        if num < min_num or (max_num is not None and num > max_num):
            continue
        nm = d["name"]
        if want_cat and categories.get(nm) != want_cat:
            continue
        if external_proofs.get(nm):
            continue
        if not _matches_name_filter(d, want_words):
            continue
        w = prior_art.work_proof(nm) if prior_art is not None else None
        if isinstance(w, dict) and w.get("sorry_free") and not detail:
            skipped_work += 1
            continue
        by_num.setdefault(num, []).append((num, src, d, w, idx))

    # Only read source files for multi-statement problems overlapping the requested page,
    # preserving declaration (file) order within each problem (Erdős 91 Plan 2).
    sorted_nums = sorted(by_num)
    total = sum(len(by_num[n]) for n in sorted_nums)
    end = offset + limit
    page: list[tuple[int, str, dict, dict | None, int]] = []
    next_num: int | None = None
    file_cache: dict[tuple[str, str], list[str] | None] = {}
    pos = 0
    for num in sorted_nums:
        grp = by_num[num]
        g_end = pos + len(grp)
        if g_end <= offset:
            pos = g_end
            continue
        if pos >= end:
            next_num = num
            break
        if len(grp) >= 2:
            def _key(x: tuple[int, str, dict, dict | None, int]) -> tuple[int, int, str]:
                fp = _file_pos(x[2], source_roots, file_cache)
                return (fp if fp is not None else x[4], x[4], x[2]["name"])
            grp.sort(key=_key)
        lo = max(0, offset - pos)
        hi = min(len(grp), end - pos)
        page.extend(grp[lo:hi])
        if g_end > end:
            next_num = num
            break
        pos = g_end

    sets: list[list[str]] = []
    rows = [_build_row(d, src, sets, sibs, prior_art, detail, work=w) for _, src, d, w, _ in page]

    out: dict[str, Any] = {
        "ok": True,
        "source": source,
        "category": want_cat or "all",
        "total": total,
        "statements": rows,
    }
    if skipped_work:
        out["skipped_work_proof"] = skipped_work
    if sets:
        out["axiom_sets"] = sets
    if end < total:
        out["next_offset"] = end
        if page and next_num is not None and next_num > page[-1][0]:
            out["next_source"] = f"erdos:unproven:{next_num}"
    out["hint"] = (
        f"unproven {want_cat or 'all'} statements without served external_proof"
        + ("" if detail else " or sorry-free work_proof")
        + "; use search(source=\"erdos:<N>\") for full prior art, offset/limit or "
          "source=\"erdos:unproven:<N>\" to page, detail=True to include work_proofs and types"
    )
    return out


# -- Memo-topic target search -----------------------------------------------------------------

def topic_profile(topic: str, text: str) -> dict:
    """Extract the mathematical subject terms and phrases of a memo file from its topic name and
    header comment (`/- ... -/` or `/-! ... -/`)."""
    head = re.match(r"\s*/-(.*?)-/", text, re.S) or re.search(r"/-!(.*?)-/", text, re.S)
    raw_head = memo.about(re.sub(r"\([^)]*\)", " ", head.group(1))) if head else ""
    clean_head = HEADER_PREFIX.sub("", raw_head).strip()
    twords = [w for w in re.findall(r"[a-z]+", nl.fold(nl.name_words(topic))) if len(w) > 2]
    hwords = [w for w in re.findall(r"[a-z]+", nl.fold(nl.spell_greek(clean_head)))
              if len(w) > 2 and w not in HEADER_STOP]
    all_words = list(dict.fromkeys(twords + hwords))
    specific = [w for w in all_words if w not in BROAD_WORDS]
    phrases: list[str] = []
    for src in (nl.name_words(topic), clean_head):
        pq = nl.phrase_query(src)
        if not pq:
            continue
        for p in pq.split(" OR "):
            inner = p.strip('"').split()
            if any(w in PHRASE_NOISE for w in inner):
                continue
            # Keep a phrase if at least one word is specific, or it is a known compound like "two squares" / "plane geometry".
            if all(w in HEADER_STOP for w in inner):
                continue
            if p not in phrases:
                phrases.append(p)
    return {
        "topic": topic,
        "module": f"AquiferMemo.{topic}",
        "head": clean_head,
        "words": all_words,
        "specific": specific,
        "phrases": phrases,
    }


def _lemma_index(docs: list[dict], topics_set: set[str]) -> sqlite3.Connection:
    """Small in-memory FTS5 index over served memo declarations for picking representative lemmas."""
    db = sqlite3.connect(":memory:")
    db.execute("CREATE VIRTUAL TABLE mm USING fts5(name UNINDEXED, topic UNINDEXED, words, doc, type, "
               "tokenize='porter unicode61 remove_diacritics 2')")
    for d in docs:
        if d.get("corpus") != "memo":
            continue
        mod = d.get("module") or ""
        if not mod.startswith("AquiferMemo."):
            continue
        topic = mod[len("AquiferMemo."):]
        if topic not in topics_set:
            continue
        tail = d["name"].rsplit(".", 1)[-1]
        nw = nl.name_words(tail)
        db.execute("INSERT INTO mm VALUES (?,?,?,?,?)", (
            d["name"], topic, f"{nw} {nl.name_gloss(nw)}".strip(),
            nl.spell_greek(d.get("doc") or ""),
            nl.const_words(d.get("type") or "") + " " + (d.get("type") or ""),
        ))
    db.commit()
    return db


def _lemma_query_terms(doc: dict) -> str:
    txt = " ".join([
        nl.name_words(doc["name"].rsplit(".", 1)[-1]),
        doc.get("doc") or "",
        " ".join(doc.get("dep_docs") or []),
        nl.const_words(doc.get("type") or ""),
    ])
    words = [w for w in re.findall(r"[a-z]+", nl.fold(nl.spell_greek(txt)))
             if len(w) > 2 and w not in LEMMA_STOP]
    return " OR ".join(f'"{w}"' for w in list(dict.fromkeys(words))[:24])


def _best_memo_lemmas(mm_db: sqlite3.Connection, topic: str, doc: dict, limit: int = 3) -> tuple[list[str], float]:
    q = _lemma_query_terms(doc)
    if not q:
        return [], 0.0
    rows = mm_db.execute(
        "SELECT name, -bm25(mm, 0, 0, 3.0, 2.5, 1.0) as s FROM mm "
        "WHERE topic = ? AND mm MATCH ? ORDER BY s DESC, name LIMIT ?",
        (topic, q, limit),
    ).fetchall()
    return [r[0] for r in rows], (rows[0][1] if rows else 0.0)


def _doc_blob(doc: dict) -> str:
    return nl.fold(" ".join([
        doc.get("name") or "", doc.get("doc") or "", doc.get("type") or "",
    ]))


def _word_in_blob(w: str, blob: str) -> bool:
    if w.endswith("ity") or (w.endswith("al") and len(w) >= 7):
        return w in blob
    return bool(re.search(r"(?<![a-z])" + re.escape(w[:max(4, len(w) - 2)]), blob))


# Stemmer-collision guard: e.g. Porter stems "regularity" -> "regular" (matching "regular pentagon")
# and "extremal" -> "extrem" (matching "extreme"). Also suppress candidates that only match a single
# broad word when a topic has no specific terms or phrases.
def _passes_stem_guard(doc: dict, profile: dict, phrase_hit: bool, broad_only: bool = False) -> bool:
    if phrase_hit:
        return True
    blob = _doc_blob(doc)
    if broad_only:
        return sum(1 for w in profile["words"] if _word_in_blob(w, blob)) >= 2
    spec = profile["specific"]
    if not spec:
        return True
    return any(_word_in_blob(w, blob) for w in spec)


async def memo_targets(nl_index, lean, memo_root: str, spec: dict, categories: dict[str, str],
                       external_proofs: dict, prior_art, source: str, limit: int,
                       offset: int = 0, name: str | None = None, detail: bool = False,
                       category: str | None = None,
                       source_roots: dict[str, str] | None = None) -> dict:
    """Find unproven formal-conjectures statements matching one or all memo library topics."""
    if "error" in spec:
        return {"ok": False, "error": spec["error"]}
    all_topics = memo.topics(memo_root)
    by_lower = {t["topic"].lower(): t for t in all_topics}
    if spec["topic"] is not None:
        hit = by_lower.get(spec["topic"].lower())
        if hit is None:
            return {"ok": False, "error": f"no memo topic {spec['topic']!r}",
                    "topics": [t["topic"] for t in all_topics]}
        chosen_topics = [hit]
    else:
        chosen_topics = all_topics

    docs, db = await nl_index.ensure_served(lean)
    want_cat = "research solved" if category is None else (None if category == "all" else category)
    want_words = _name_words(name or "")
    min_num, max_num = spec["min_num"], spec["max_num"]
    sibs = sibling_summary(docs, want_cat, categories, external_proofs, prior_art)

    # Filter eligible target statements upfront (keep sorry-free work_proofs until after topic match
    # so `skipped_work_proof` counts only worked statements that actually matched the topic(s)).
    eligible: dict[str, tuple[dict, tuple[int, str] | None, dict | None]] = {}
    for d in docs:
        if d.get("corpus") != "formal-conjectures" or d.get("status") != "unproven":
            continue
        nm = d["name"]
        if want_cat and categories.get(nm) != want_cat:
            continue
        if external_proofs.get(nm):
            continue
        en = erdos_num(d)
        if min_num is not None:
            if en is None or en[0] < min_num or (max_num is not None and en[0] > max_num):
                continue
        if not _matches_name_filter(d, want_words):
            continue
        w = prior_art.work_proof(nm) if prior_art is not None else None
        eligible[nm] = (d, en, w)

    profiles: dict[str, dict] = {}
    topic_counts: dict[str, int] = {}
    for t in chosen_topics:
        path = os.path.join(memo_root, "AquiferMemo", t["topic"] + ".lean")
        if os.path.exists(path):
            profiles[t["topic"]] = topic_profile(t["topic"], memo.read(path))
            topic_counts[t["topic"]] = t["count"]

    mm_db = _lemma_index(docs, set(profiles))
    skipped_work = 0
    try:
        # Match each topic against the statement's own columns (`nl.MEMO_COLUMNS`, excluding Mathlib
        # `dep_docs` and `module_doc` so generic words in `Collinear`/`ConvexIndep` do not cross-match).
        cols = nl.MEMO_COLUMNS
        w_bm25 = ", ".join(str(x) for x in nl.WEIGHTS)
        # per statement: list of (normalized_score, raw_score, topic, phrase_hit)
        per_stmt: dict[str, list[tuple[float, float, str, bool]]] = {}
        topics_matched: dict[str, int] = {}

        for topic, prof in profiles.items():
            clauses = list(prof["phrases"]) + [f'"{w}"' for w in prof["specific"]]
            broad_only = not clauses
            if broad_only:
                clauses = [f'"{w}"' for w in prof["words"]]
            if not clauses:
                continue
            req_q = f"{cols} : (" + " OR ".join(clauses) + ")"
            rows = db.execute(
                f"SELECT d.name, -bm25(nl, {w_bm25}) as s FROM nl "
                f"JOIN nl_docs d ON d.id = nl.rowid "
                f"WHERE nl MATCH ? ORDER BY s DESC, d.name LIMIT 300",
                (req_q,),
            ).fetchall()
            pbonus: dict[str, float] = {}
            if prof["phrases"]:
                pq = f"{cols} : (" + " OR ".join(prof["phrases"]) + ")"
                for nm, s in db.execute(
                        f"SELECT d.name, -bm25(nl, {w_bm25}) FROM nl "
                        f"JOIN nl_docs d ON d.id = nl.rowid WHERE nl MATCH ?", (pq,)):
                    if nm in eligible:
                        pbonus[nm] = s

            topic_hits: list[tuple[float, str, bool]] = []
            for nm, base in rows:
                if nm not in eligible:
                    continue
                doc, _, w = eligible[nm]
                ph = nm in pbonus
                if not _passes_stem_guard(doc, prof, ph, broad_only=broad_only):
                    continue
                if isinstance(w, dict) and w.get("sorry_free") and not detail:
                    per_stmt.setdefault(nm, [])  # record worked match for accurate skipped count
                    continue
                raw_score = base + 1.5 * pbonus.get(nm, 0.0)
                # Down-weight 1-lemma tutorial topics (e.g. Triangle) unless their lemma matches well.
                if topic_counts.get(topic, 0) <= 2:
                    raw_score *= 0.4
                topic_hits.append((raw_score, nm, ph))

            if not topic_hits:
                continue
            topic_hits.sort(key=lambda x: (-x[0], x[1]))
            topics_matched[topic] = len(topic_hits)
            top_s = topic_hits[0][0] or 1.0
            for rank, (raw_s, nm, ph) in enumerate(topic_hits):
                # Combine within-topic rank/relative score with saturated absolute BM25 quality
                # so weak-match topics do not tie with strong-match topics across topics.
                rel = (raw_s / top_s) * 0.6 + (1.0 / (1.0 + 0.15 * rank)) * 0.4
                pos_s = max(raw_s, 0.0)
                abs_q = pos_s / (pos_s + 6.0)
                norm = rel * 0.45 + abs_q * 0.55
                if ph:
                    norm += 0.15
                if topic_counts.get(topic, 0) <= 2:
                    norm *= 0.5
                per_stmt.setdefault(nm, []).append((norm, raw_s, topic, ph))

        # Rank candidates and attach representative memo lemmas.
        ranked: list[tuple[float, int, str, list[str], list[str]]] = []
        for nm, hits in per_stmt.items():
            if not hits:
                skipped_work += 1
                continue
            hits.sort(key=lambda x: (-x[0], -x[1], x[2]))
            doc, en, _ = eligible[nm]
            scored_hits: list[tuple[float, float, str, list[str], float]] = []
            for h_norm, _, t, _ in hits[:3]:
                t_lemmas, t_lem_score = _best_memo_lemmas(mm_db, t, doc, limit=3)
                lem_bonus = min(t_lem_score, 25.0) * 0.05
                scored_hits.append((h_norm + lem_bonus, h_norm, t, t_lemmas, t_lem_score))
            scored_hits.sort(key=lambda x: (-x[0], -x[1], x[2]))
            best_score, _, primary_topic, lemmas, lem_score = scored_hits[0]
            top_topics = [x[2] for x in scored_hits]
            # Drop tiny-topic hits with zero lemma overlap.
            if topic_counts.get(primary_topic, 0) <= 2 and lem_score <= 0.0 and len(top_topics) == 1:
                continue
            combined = best_score + 0.02 * (len(top_topics) - 1)
            sib = sibs.get(doc.get("module") or "")
            if sib and sib.get("external_proof", 0) >= 1:
                combined *= 0.5
            num_key = en[0] if en is not None else 10**9
            ranked.append((combined, num_key, nm, top_topics, lemmas))
    finally:
        mm_db.close()

    by_number = min_num is not None
    file_cache: dict[tuple[str, str], list[str] | None] = {}
    multi_nums: set[int] = set()
    if by_number and source_roots:
        counts: dict[int, int] = {}
        for _, num_key, _, _, _ in ranked:
            counts[num_key] = counts.get(num_key, 0) + 1
        multi_nums = {k for k, v in counts.items() if v >= 2}

    if by_number:
        def _num_key(x: tuple[float, int, str, list[str], list[str]]) -> tuple[int, float, int, str]:
            fp = _file_pos(eligible[x[2]][0], source_roots, file_cache) if x[1] in multi_nums else None
            return (x[1], -x[0], fp if fp is not None else 10**9, x[2])
        ranked.sort(key=_num_key)
    else:
        ranked.sort(key=lambda x: (-x[0], x[1], x[2]))

    total = len(ranked)
    end = offset + limit
    page = ranked[offset:end]
    sets: list[list[str]] = []
    rows = []
    for _, _, nm, top_topics, lemmas in page:
        doc, en, w = eligible[nm]
        src = en[1] if en is not None else ((doc.get("sources") or [None])[0])
        extra: dict[str, Any] = {"memo_topics": top_topics}
        if lemmas:
            extra["memo_lemmas"] = lemmas
        rows.append(_build_row(doc, src, sets, sibs, prior_art, detail, work=w, extra=extra))

    out: dict[str, Any] = {
        "ok": True,
        "source": source,
        "category": want_cat or "all",
        "order": "number" if by_number else "relevance",
        "total": total,
        "statements": rows,
    }
    if spec["topic"] is not None:
        out["topic"] = chosen_topics[0]["topic"]
    elif topics_matched:
        out["topics_matched"] = dict(sorted(topics_matched.items(), key=lambda kv: (-kv[1], kv[0])))
    if skipped_work:
        out["skipped_work_proof"] = skipped_work
    if sets:
        out["axiom_sets"] = sets
    if end < total:
        out["next_offset"] = end
    out["hint"] = (
        f"unproven {want_cat or 'all'} statements matching memo library"
        + (f" topic {chosen_topics[0]['topic']}" if spec["topic"] is not None else "")
        + "; use source=\"memo:targets:<Topic>\" to narrow, source=\"memo:targets[:<Topic>]:<N>\" "
          "for problem-number order from N, detail=True to include sorry-free work_proofs and types"
    )
    return out
