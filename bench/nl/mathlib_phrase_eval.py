"""Effect of Mathlib's docstrings and of the phrase ranking on the natural-language search
(dogfooding, 2026-12-01). No model calls: reuses the saved queries of ADR 0014 evaluation 1.

Usage: server/.venv/bin/python -I bench/nl/mathlib_phrase_eval.py [out.json]

For each variant (phrases on/off x Mathlib on/off), counts the T1 tasks where a lemma of the same
problem is in the top 5 of some query (as `query_eval.py`, with the same hiding), and the queries
that hit. Mathlib entries compete for those 5 places, so adding Mathlib can lower this count; the
dogfooding queries show what Mathlib adds. The dogfooding queries were written before this change
(USAMO 1988 P4 log) except the last two, written afterwards from the same proof.
"""
import asyncio
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "server"))
sys.path.insert(0, str(ROOT / "bench/nl"))
from aquifer_mcp.lean import LeanServer  # noqa: E402
from aquifer_mcp.nl import NLIndex, load_summaries, mathlib_doc  # noqa: E402

TOP = 5
SUMMARIES = [ROOT / "ingest/work/serve/nl-summaries-compfiles.ndjson",
             ROOT / "ingest/work/serve/nl-descriptions-compfiles.ndjson"]
VARIANTS = {"before": (("words", "symbols"), False), "phrases": (("words", "symbols", "phrases"), False),
            "mathlib": (("words", "symbols"), True), "mathlib+phrases": (("words", "symbols", "phrases"), True)}
DOGFOOD = [  # (query, expected Mathlib names)
    ("circumcenter of the triangle formed by the incenter and two vertices lies on the circumcircle "
     "(incenter-excenter lemma, midpoint of arc)", ["Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter"]),
    ("point equidistant from the vertices of a simplex in its affine span is the circumcenter",
     ["Affine.Simplex.eq_circumcenter_of_dist_eq"]),
    ("angle bisector from a vertex through the incenter meets the circumcircle again at a point equidistant "
     "from the other two vertices and the incenter", ["Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter"]),
]


def hidden_view(docs, task):
    from aquifer_mcp.nl import hide_denied
    return hide_denied([d for d in docs if d["name"] not in task["hidden"]], set(task.get("deny_sources", [])))


async def no_describe(lean, out, proved_only):
    return out


async def main() -> None:
    work = ROOT / "ingest/work"
    s = work / "serve"
    server = LeanServer(str(work / "served"), str(ROOT / "lean/.lake/build/bin/aquifer-serve"), [
        "--modules", "Mathlib,AquiferServed",
        "--corpus", "compfiles", str(s / "compfiles-keys.ndjson"), str(work / "exports/compfiles/sources.ndjson"),
        "--corpus", "formal-conjectures", str(s / "fc-keys.ndjson"), str(work / "exports/fc/sources.ndjson"),
        "--local", str(s / "served-local.ndjson")])
    try:
        docs = await NLIndex().fetch(server)
        served = {d["name"] for d in docs}
        mathlib = [mathlib_doc(d) for d in await NLIndex().fetch(server, "mathlib_doc_page") if d["name"] not in served]
    finally:
        await server.stop()
    NLIndex.describe_mathlib = staticmethod(no_describe)  # types are not needed for ranking
    summaries = load_summaries([str(p) for p in SUMMARIES])
    tasks = [json.loads(l) for l in open(ROOT / "bench/stage2/tasks-t1.jsonl")]
    queries = json.load(open(ROOT / "bench/nl/results/query-eval-desc.queries.json"))
    out = {"top": TOP, "mathlib_docs": len(mathlib), "variants": {}}
    for v, (parts, with_mathlib) in VARIANTS.items():
        task_hits = query_hits = mathlib_in_top = 0
        for t in tasks:
            idx = NLIndex(summaries=summaries)
            idx.load(hidden_view(docs, t) + (mathlib if with_mathlib else []))
            hit = False
            for q in queries[t["task"]]:
                res = await idx.search(None, q, TOP, parts=parts)
                h = any(r["import"] == t["module"] for r in res)
                hit, query_hits = hit or h, query_hits + h
                mathlib_in_top += sum(r["corpus"] == "mathlib" for r in res)
            task_hits += hit
        idx = NLIndex(summaries=summaries)
        idx.load(docs + (mathlib if with_mathlib else []))
        ranks = []
        for q, expected in DOGFOOD:
            res = await idx.search(None, q, 50, proved_only=True, parts=parts)
            names = [r["name"] for r in res]
            ranks.append(next((i + 1 for i, n in enumerate(names) if n in expected), None))
        nq = sum(len(queries[t["task"]]) for t in tasks)
        out["variants"][v] = {"tasks": f"{task_hits}/{len(tasks)}", "queries": f"{query_hits}/{nq}",
                              "mathlib_results_in_top5": mathlib_in_top, "dogfood_ranks": ranks}
        print(v, out["variants"][v], flush=True)
    if len(sys.argv) > 1:
        json.dump(out, open(sys.argv[1], "w"), indent=1)


asyncio.run(main())
