"""Write a natural-language summary of each stored statement with a model (ADR 0014 §summaries).

Usage: server/.venv/bin/python -I bench/nl/summarize.py <docs.json> <out summaries.ndjson>
           [--corpus compfiles] [--batch 40] [--model sonnet]

<docs.json> is the list of `nl_page` documents (NLIndex.fetch). For each statement of the corpus,
the model sees its name, type, docstring and the docstrings of the definitions it uses (not the
module's problem text) and writes one or two sentences on what it asserts, without competition
names, years, problem numbers or Lean names. Output lines: {"name", "summary", "model", "date"}
(provenance, CLAUDE.md §2 invariant 6). Finished names are skipped, so the run can be resumed;
a usage-limit message stops it without writing anything for that batch.

The summaries are retrieval aids only: they are not verified and never count as evidence of what a
statement says (the kernel-checked type does).
"""
import argparse
import datetime
import json
import os
import re
import subprocess
import sys

PROMPT = """Below are statements from a library of Lean 4 theorems (Mathlib notation). For each, \
write one or two sentences in plain mathematical English saying what it asserts, the way a \
mathematician would describe it when looking for it in a library: name the key objects and the \
conclusion, and give the general idea rather than restating every hypothesis. Do not mention \
competitions, years, problem numbers or Lean identifiers. If a statement uses a definition \
specific to the library, describe that definition's meaning from its description.

{items}

Answer with one JSON object mapping each item number (as a string) to its summary, and nothing else."""

BANNED = re.compile(r"\b(IMO|USAMO|USA|olympiad|19\d\d|20\d\d)\b", re.I)


def item(i: int, d: dict) -> str:
    deps = "; ".join(x[:200] for x in (d.get("dep_docs") or [])[:6])
    doc = " ".join((d.get("doc") or "").split())[:400]
    return f"[{i}] {d['name'].split('.', 1)[-1]}\n  type: {d['type'][:900]}" + \
        (f"\n  doc: {doc}" if doc else "") + (f"\n  definitions used: {deps}" if deps else "")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("docs")
    ap.add_argument("out")
    ap.add_argument("--corpus", default="compfiles")
    ap.add_argument("--batch", type=int, default=40)
    ap.add_argument("--model", default="sonnet")
    a = ap.parse_args()
    docs = [d for d in json.load(open(a.docs)) if d.get("corpus") == a.corpus]
    done = set()
    if os.path.exists(a.out):
        done = {json.loads(l)["name"] for l in open(a.out)}
    todo = [d for d in docs if d["name"] not in done]
    print(f"{len(docs)} statements, {len(todo)} to summarize", flush=True)
    for k in range(0, len(todo), a.batch):
        batch = todo[k:k + a.batch]
        prompt = PROMPT.format(items="\n\n".join(item(i, d) for i, d in enumerate(batch)))
        p = subprocess.run(["claude", "-p", prompt, "--output-format", "json", "--model", a.model,
                            "--tools", "", "--no-session-persistence"],
                           capture_output=True, text=True, timeout=900, cwd="/tmp")
        try:
            res = json.loads(p.stdout)
        except json.JSONDecodeError:
            res = {"is_error": True, "result": p.stdout[-500:] + p.stderr[-500:]}
        text = str(res.get("result", ""))
        if res.get("is_error") or p.returncode != 0:
            if re.search(r"usage limit|rate limit|limit reached|resets at|hit your .*limit", text, re.I):
                print(f"usage limit reached after {len(done)} summaries: {text[-200:]}", flush=True)
                sys.exit(2)
            print(f"batch {k} failed: {text[-300:]}", flush=True)
            continue
        m = re.search(r"\{.*\}", text, re.S)
        try:
            got = json.loads(m.group(0)) if m else {}
        except json.JSONDecodeError:
            got = {}
        date = datetime.date.today().isoformat()
        with open(a.out, "a") as f:
            for i, d in enumerate(batch):
                s = got.get(str(i))
                if not isinstance(s, str) or not s.strip():
                    continue
                s = " ".join(s.split())
                f.write(json.dumps({"name": d["name"], "summary": s, "model": a.model, "date": date,
                                    "flag": bool(BANNED.search(s))}, ensure_ascii=False) + "\n")
                done.add(d["name"])
        print(f"{min(k + a.batch, len(todo))}/{len(todo)} (written {len(done)})", flush=True)
    print("SUMMARIES DONE", flush=True)


if __name__ == "__main__":
    main()
