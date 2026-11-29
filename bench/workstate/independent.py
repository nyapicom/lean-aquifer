"""Compare four retrieval modes on miniF2F files selected independently of Compfiles."""
import asyncio
import hashlib
import json
import re
import sys
import tempfile
import time
from pathlib import Path

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

ROOT = Path(__file__).resolve().parents[2]
WORK = ROOT / "ingest/work"
OUT = ROOT / "bench/workstate/results/minif2f-pilot.json"
MODES = ("none", "type", "lexical", "auto")


def inputs(path):
    source = path.read_text()
    signature = source.split("theorem " + path.stem, 1)[1].split(":= by sorry")[0].strip()
    if signature.startswith(":"):
        goal = signature[1:].strip()
    else:
        binders, conclusion = signature.rsplit(") :", 1)
        goal = f"∀ {binders}), {conclusion.strip()}"
    # Closed-term parsing does not activate the file's scoped postfix notation.
    goal = re.sub(r"(\d+)!", r"(Nat.factorial \1)", goal.replace("λ ", "fun "))
    opens = re.search(r"^open (.+)$", source, re.M)[1].split()
    return goal, opens


def proof_file(goal, opens, candidates):
    lines = ["import Mathlib"]
    lines.extend("import " + module for module in sorted({c["module"] for c in candidates}))
    lines += ["open " + " ".join(opens), "set_option maxHeartbeats 50000",
              "theorem task : " + goal + " := by", "  first"]
    lines.extend("  | " + c["hint"] for c in candidates if c["proof_checked"])
    lines += ["  | intros", "    first"]
    if candidates:
        names = ", ".join(c["name"] for c in candidates)
        lines.append("    | solve_by_elim only [" + names + "]")
    for tactic in ["omega", "norm_num at *", "linarith", "positivity"]:
        lines.append("    | solve | " + tactic)
    return "\n".join(lines) + "\n"


async def call(client, name, **kwargs):
    result = await client.call_tool(name, kwargs)
    if result.isError:
        raise RuntimeError(result.content)
    data = json.loads(result.content[0].text)
    if not data.get("ok") or data.get("lexical_error"):
        raise RuntimeError(data)
    return data


async def evaluate(client, rows, files):
    start = time.monotonic()
    await call(client, "search", goal="True", mode="lexical", limit=1)
    warmup = time.monotonic() - start
    for path in files:
        goal, opens = inputs(path)
        arms = {}
        for mode in MODES:
            start = time.monotonic()
            candidates = []
            if mode != "none":
                search = await call(client, "search", goal=goal, opens=opens, mode=mode, limit=3)
                candidates = (search.get("candidates", []) + search.get("related", []))[:3]
            body = proof_file(goal, opens, candidates)
            result = await call(client, "check", file=body, suggest=False)
            arms[mode] = {
                "hits": [c["name"] for c in candidates], "passed_check": result["passed"],
                "seconds": round(time.monotonic() - start, 3),
                "errors": [m["text"][:400] for m in result["messages"] if m["severity"] == "error"],
            }
            if result["passed"]:
                arms[mode]["file"] = body
        rows.append(dict(task=path.stem, goal=goal, opens=opens, arms=arms,
                         source_sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
        print(path.stem, [a["passed_check"] for a in arms.values()], flush=True)
    audits = {}
    for row in rows:
        for arm in row["arms"].values():
            if arm["passed_check"]:
                body = arm["file"]
                if body not in audits:
                    audits[body] = await call(client, "verify", file=body)
                arm["audit"] = audits[body]
    return warmup


async def main():
    paths = (WORK / "miniF2F-lean4/MiniF2F/Test").glob("*.lean")
    files = sorted(paths, key=lambda p: hashlib.sha256(p.stem.encode()).digest())[:6]
    if len(files) != 6:
        raise RuntimeError("expected six miniF2F Test files")
    rows = []
    with tempfile.TemporaryDirectory() as td:
        args = ["-m", "aquifer_mcp.main", "--project", str(WORK / "compfiles"),
                "--serve-bin", str(ROOT / "lean/.lake/build/bin/aquifer-serve"),
                "--modules", "Mathlib,Compfiles", "--corpus", "compfiles",
                str(WORK / "serve/compfiles-keys.ndjson"),
                str(WORK / "exports/compfiles/sources.ndjson"), str(WORK / "compfiles"),
                "--attempts", str(Path(td) / "attempts")]
        cfg = StdioServerParameters(command=sys.executable, cwd=str(ROOT / "server"), args=args)
        async with stdio_client(cfg) as (reader, writer), ClientSession(reader, writer) as client:
            await client.initialize()
            warmup = await evaluate(client, rows, files)
    OUT.write_text(json.dumps(dict(warmup_seconds=warmup, rows=rows), ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    asyncio.run(main())
