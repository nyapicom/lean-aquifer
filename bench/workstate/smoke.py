"""Exercise work-state suggestions and compile the returned proofs on real Compfiles results.

Run with server/.venv/bin/python bench/workstate/smoke.py [output.json]. Requires the existing
ingest/work/compfiles and ingest/work/serve artifacts; does not call an AI model or the network.
These selected examples are integration checks, not a measurement of general retrieval utility.
"""
import asyncio
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from public_logs import clean
sys.path.insert(0, str(ROOT / "server"))
from aquifer_mcp.lean import LeanServer
from aquifer_mcp.verify import verify_file

CASES = [
    ("closed_goal", "import Mathlib\n\ntheorem task : ∀ n : ℕ, Nat.Coprime (21 * n + 4) (14 * n + 3) := by\n  sorry\n", "sorry"),
    ("local_definition", "import Mathlib\n\ntheorem task (n : ℕ) : Nat.Coprime (21 * (n + 1) + 4) (14 * (n + 1) + 3) := by\n  let m := n + 1\n  change Nat.Coprime (21 * m + 4) (14 * m + 3)\n  sorry\n", "sorry"),
    ("tactic_error", "import Mathlib\n\ntheorem task (n : ℕ) : Nat.Coprime (21 * n + 4) (14 * n + 3) := by\n  exact True.intro\n", "exact True.intro"),
    ("hard_result_with_hypotheses", "import Mathlib\n\ntheorem task (n : ℕ) (hn : 0 < n) : n + 1 ∣ ∑ i ∈ Finset.range (n + 1), n.choose i ^ 4 := by\n  have hk : Even (4 : ℕ) := by decide\n  sorry\n", "sorry"),
]


async def main():
    work = ROOT / "ingest/work"
    project = str(work / "compfiles")
    binary = str(ROOT / "lean/.lake/build/bin/aquifer-serve")
    server = LeanServer(project, binary, [
        "--modules", "Mathlib,Compfiles", "--corpus", "compfiles",
        str(work / "serve/compfiles-keys.ndjson"), str(work / "exports/compfiles/sources.ndjson")])
    report = {"purpose": "selected integration cases, not a benchmark of general utility", "cases": []}
    started = time.monotonic()
    try:
        report["ping"] = await server.request({"op": "ping"})
        report["startup_seconds"] = round(time.monotonic() - started, 3)
        for name, source, marker in CASES:
            started = time.monotonic()
            result = await server.request({"op": "check", "file": source, "suggest": True})
            row = {"case": name, "source": source, "seconds": round(time.monotonic() - started, 3),
                   "check_passed": result.get("passed"), "suggestions": result.get("suggestions", [])}
            choices = [c for site in row["suggestions"] for c in site["candidates"] if c.get("proof_checked")]
            if choices:
                candidate = choices[0]
                repaired = source.replace("  " + marker, "  " + candidate["hint"].replace("\n", "\n  "), 1)
                row["without_required_import"] = repaired
                row["final_file"] = repaired.replace("import Mathlib\n", "import Mathlib\nimport " + candidate["import"] + "\n", 1)
                row["selected"] = candidate["name"]
            else:
                row["error"] = result.get("error", "no checked exact suggestion")
            report["cases"].append(row)
            print(name, row.get("selected", row.get("error")), flush=True)
        empty = await server.request({"op": "search", "goal": "False"})
        report["negative_query"] = empty
    finally:
        await server.stop()
    for row in report["cases"]:
        if "final_file" not in row:
            continue
        row["missing_import_verification"] = await verify_file(project, binary, row.pop("without_required_import"))
        row["verification"] = await verify_file(project, binary, row["final_file"])
        print(row["case"], "compiled proof:", row["verification"].get("passed"), flush=True)
    report["source_sha256"] = {
        str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in [ROOT / "lean/Aquifer/Serve/Search.lean", ROOT / "lean/Aquifer/Serve/Check.lean",
                  ROOT / "lean/AquiferServe.lean", ROOT / "server/aquifer_mcp/verify.py"]}
    output = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "bench/workstate/results/smoke.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(clean(report), ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    assert all(r.get("verification", {}).get("passed") for r in report["cases"]), output
    assert all(not r["missing_import_verification"]["passed"] for r in report["cases"]), output
    assert empty.get("ok") and not empty.get("candidates"), empty
    print("All four returned proofs compiled and passed the axiom audit; missing imports failed.", flush=True)


if __name__ == "__main__":
    asyncio.run(main())
