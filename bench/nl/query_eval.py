"""Can a solver that does not know the stored lemmas find them with its own English queries?
(ADR 0014, evaluation 1)

Usage: server/.venv/bin/python -I bench/nl/query_eval.py [--tasks bench/stage2/tasks-t1.jsonl]
           [--out bench/nl/results/query-eval.json] [--model sonnet]

For each task (a Compfiles problem, T1), a model gets only the Lean statement (no problem name, no
tools) and writes up to five English queries for intermediate lemmas or known results it would
look for. Each query is run on the natural-language index with the task hidden as in T1:
the problem theorem is left out, and the module's problem text and the words of the module name
("imo 2017 p 6") are removed from the documents of the task's own module, so that the module
cannot be found by recognizing the problem. A hit is a statement of the task's own module (one of
its auxiliary lemmas) in the top 5 of a query. Hits are compared for the fused ranking, the word
ranking alone and the symbol ranking alone (the ADR 0012 lexical search applied to the queries).

Queries are cached (<out>.queries.json): reruns do not call the model again. A same-module hit
says the lemma was reachable, not that it was useful; see the per-query records.
"""
import argparse
import asyncio
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "server"))
from aquifer_mcp.lean import LeanServer  # noqa: E402
from aquifer_mcp.nl import NLIndex, name_words  # noqa: E402

PROMPT = """You are about to prove the following theorem in Lean 4 with Mathlib.

```lean
theorem task : {statement} := by
  sorry
```

A search engine over a library of already proved Lean lemmas is available. It takes plain-English \
queries. Before proving, write the queries you would send: up to five, each describing one \
intermediate lemma, auxiliary fact or known result that would help (in your own words, with \
formulas if useful). Do not name the competition, year or problem number.

Answer with a JSON array of strings only."""

TOP = 5
PARTS = {"fused": ("words", "symbols"), "words": ("words",), "symbols": ("symbols",)}


def ask_model(statement: str, model: str) -> list[str]:
    out = subprocess.run(["claude", "-p", PROMPT.format(statement=statement), "--output-format", "json",
                          "--model", model, "--tools", "", "--no-session-persistence"],
                         capture_output=True, text=True, timeout=600, cwd="/tmp")
    text = json.loads(out.stdout)["result"]
    m = re.search(r"\[.*\]", text, re.S)
    return [q for q in json.loads(m.group(0)) if isinstance(q, str)][:5] if m else []


def hidden_view(docs: list[dict], task: dict) -> list[dict]:
    """The documents as the solver of `task` may see them: as the served index with the task's
    theorem excluded and its source denied (`hide_denied`: no problem text, no module name in the
    name or type, no competition names in AI-written descriptions)."""
    from aquifer_mcp.nl import hide_denied
    return hide_denied([d for d in docs if d["name"] not in task["hidden"]], set(task.get("deny_sources", [])))


async def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--tasks", default=str(ROOT / "bench/stage2/tasks-t1.jsonl"))
    ap.add_argument("--out", default=str(ROOT / "bench/nl/results/query-eval.json"))
    ap.add_argument("--model", default="sonnet")
    ap.add_argument("--summaries", action="append", default=[],
                    help="AI-written descriptions (summarize.py output) to index")
    a = ap.parse_args()
    tasks = [json.loads(l) for l in open(a.tasks)]
    from aquifer_mcp.nl import load_summaries
    summaries = load_summaries(a.summaries)
    qpath = Path(a.out).with_suffix(".queries.json")
    queries = json.load(open(qpath)) if qpath.exists() else {}
    for t in tasks:
        if t["task"] not in queries:
            queries[t["task"]] = ask_model(t["statement"], a.model)
            json.dump(queries, open(qpath, "w"), ensure_ascii=False, indent=1)
            print(t["task"], queries[t["task"]], flush=True)

    work = ROOT / "ingest/work"
    s = work / "serve"
    server = LeanServer(str(work / "served"), str(ROOT / "lean/.lake/build/bin/aquifer-serve"), [
        "--modules", "Mathlib,AquiferServed",
        "--corpus", "compfiles", str(s / "compfiles-keys.ndjson"), str(work / "exports/compfiles/sources.ndjson"),
        "--corpus", "formal-conjectures", str(s / "fc-keys.ndjson"), str(work / "exports/fc/sources.ndjson"),
        "--local", str(s / "served-local.ndjson")])
    try:
        docs = await NLIndex().fetch(server)
    finally:
        await server.stop()

    rows, totals = [], {k: 0 for k in PARTS}
    for t in tasks:
        idx = NLIndex(summaries=summaries)
        idx.load(hidden_view(docs, t))
        named = [q for q in queries[t["task"]] if re.search(r"\b(19|20)\d\d\b|\b(imo|usamo|usa)\b", q, re.I)]
        per = {"task": t["task"], "module": t["module"], "queries": [], "names_competition": named}
        for q in queries[t["task"]]:
            rec = {"query": q}
            for k, parts in PARTS.items():
                res = await idx.search(None, q, TOP, parts=parts)
                rec[k] = [(r["name"], r["import"] == t["module"]) for r in res]
            per["queries"].append(rec)
        for k in PARTS:
            per[f"hit_{k}"] = any(any(same for _, same in r[k]) for r in per["queries"])
            totals[k] += per[f"hit_{k}"]
        # control: another task's queries against this task's view (chance of a same-module hit)
        other = tasks[(tasks.index(t) + 1) % len(tasks)]
        ctrl = False
        for q in queries[other["task"]]:
            res = await idx.search(None, q, TOP)
            ctrl = ctrl or any(r["import"] == t["module"] for r in res)
        per["hit_control_other_queries"] = ctrl
        totals["control_other_queries"] = totals.get("control_other_queries", 0) + ctrl
        rows.append(per)
        print(t["task"], {k: per[f"hit_{k}"] for k in PARTS}, flush=True)
    n = len(rows)
    summary = {k: f"{v}/{n}" for k, v in totals.items()}
    print("tasks with a same-module lemma in the top 5 of some query:", summary)
    json.dump({"top": TOP, "descriptions": len(summaries), "summary": summary, "tasks": rows}, open(a.out, "w"), ensure_ascii=False, indent=1)


asyncio.run(main())
