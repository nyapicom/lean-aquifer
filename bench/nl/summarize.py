"""Write a natural-language summary of each stored statement with a model (ADR 0014 §summaries).

Usage: server/.venv/bin/python -I bench/nl/summarize.py <docs.json> <out.ndjson>
           [--corpus compfiles] [--batch 40] [--model sonnet] [--kind all|uses] [--only-in summaries.ndjson]
           [--skip-in summaries.ndjson]

--kind all writes three kinds of descriptions per statement (the search should match how a solver
looks for a lemma, not only what the lemma says):
  summary: what it asserts;
  uses:    two or three queries a solver would type when it needs it ("to show ... when ...");
  names:   the usual names of the fact or technique (e.g. "rearrangement inequality").
--kind uses writes only uses and names (for statements that already have a summary; restrict with
--only-in, or leave those out with --skip-in).

<docs.json> is the list of `nl_page` documents (NLIndex.fetch). For each statement of the corpus,
the model sees its name, type, docstring and the docstrings of the definitions it uses (not the
module's problem text) and writes one or two sentences on what it asserts, without competition
names, years, problem numbers or Lean names. Output lines: {"name", "summary", "model", "date"}
(provenance, AGENTS.md §2 invariant 6). Finished names are skipped, so the run can be resumed;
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

PROMPT_ALL = """Below are statements from a library of Lean 4 theorems (Mathlib notation). Another \
AI proving theorems will search this library in plain English when it needs a lemma. For each \
statement write:
- "summary": one or two sentences in plain mathematical English saying what it asserts (key \
objects and conclusion, the general idea rather than every hypothesis);
- "uses": two or three short search queries that a prover would type when this lemma is what it \
needs, phrased from the prover's side: what it wants to show or where it is stuck (e.g. "bound a \
sum of products of two sorted sequences over all permutations", "show n^4 + 4k^4 is not prime"). \
Vary them: the goal it closes, the step of a proof it performs, the situation where it applies;
- "names": the usual names of the fact, identity or technique if any (e.g. "rearrangement \
inequality", "Sophie Germain identity", "pigeonhole principle"), otherwise an empty list.
Do not mention competitions, years, problem numbers or Lean identifiers. If a statement uses a \
definition specific to the library, use that definition's meaning from its description.

{items}

Answer with one JSON object mapping each item number (as a string) to an object with keys \
"summary", "uses", "names", and nothing else."""

PROMPT_USES = PROMPT_ALL.replace(PROMPT_ALL[PROMPT_ALL.index('- "summary"'):PROMPT_ALL.index('- "uses"')], "") \
    .replace('"summary", "uses", "names", and nothing else', '"uses", "names", and nothing else')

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
    ap.add_argument("--kind", choices=["summary", "all", "uses"], default="summary")
    ap.add_argument("--only-in", default=None)
    ap.add_argument("--skip-in", default=None)
    a = ap.parse_args()
    docs = [d for d in json.load(open(a.docs)) if d.get("corpus") == a.corpus]
    names_in = lambda p: {json.loads(l)["name"] for l in open(p)} if p and os.path.exists(p) else set()
    if a.only_in:
        keep = names_in(a.only_in)
        docs = [d for d in docs if d["name"] in keep]
    if a.skip_in:
        drop = names_in(a.skip_in)
        docs = [d for d in docs if d["name"] not in drop]
    template = {"summary": PROMPT, "all": PROMPT_ALL, "uses": PROMPT_USES}[a.kind]
    done = set()
    if os.path.exists(a.out):
        done = {json.loads(l)["name"] for l in open(a.out)}
    todo = [d for d in docs if d["name"] not in done]
    print(f"{len(docs)} statements, {len(todo)} to summarize", flush=True)
    for k in range(0, len(todo), a.batch):
        batch = todo[k:k + a.batch]
        prompt = template.format(items="\n\n".join(item(i, d) for i, d in enumerate(batch)))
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
                g = got.get(str(i))
                if a.kind == "summary":
                    if not isinstance(g, str) or not g.strip():
                        continue
                    rec = {"summary": " ".join(g.split())}
                else:
                    if not isinstance(g, dict):
                        continue
                    rec = {"uses": [" ".join(str(u).split()) for u in g.get("uses") or [] if str(u).strip()],
                           "names": [" ".join(str(u).split()) for u in g.get("names") or [] if str(u).strip()]}
                    if a.kind == "all":
                        if not isinstance(g.get("summary"), str) or not g["summary"].strip():
                            continue
                        rec["summary"] = " ".join(g["summary"].split())
                    if not rec["uses"]:
                        continue
                text = json.dumps(rec, ensure_ascii=False)
                f.write(json.dumps({"name": d["name"], **rec, "model": a.model, "date": date,
                                    "flag": bool(BANNED.search(text))}, ensure_ascii=False) + "\n")
                done.add(d["name"])
        print(f"{min(k + a.batch, len(todo))}/{len(todo)} (written {len(done)})", flush=True)
    print("SUMMARIES DONE", flush=True)


if __name__ == "__main__":
    main()
