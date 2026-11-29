"""Smoke test of the natural-language search (ADR 0014) on the served corpora.

Usage: server/.venv/bin/python -I bench/nl/smoke.py [out.json]

Builds the index through `nl_page` and runs fixed English queries, each written from a task's
mathematical content without the stored lemma's name, and reports the rank of the expected
statement. Queries and expectations were fixed before the first run; see ADR 0014 for what this
does and does not measure.
"""
import asyncio
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "server"))
from aquifer_mcp.lean import LeanServer  # noqa: E402
from aquifer_mcp.nl import NLIndex  # noqa: E402

# (query, expected statement names: any of them counts)
CASES = [
    ("product of two homogeneous polynomials in two variables, evaluation is multiplicative",
     ["Imo2017P6.HForm.eval_mul"]),
    ("functional equation f(x + 1/y) + f(y + 1/z) + f(z + 1/x) = 1 for positive reals with xyz = 1",
     ["Usa2018P2.forward"]),
    ("monic polynomial with nonnegative coefficients, P(a_m) equals the product of the next k terms, "
     "the sequence is an arithmetic progression", ["Imo2023P3.backward_main"]),
    ("n divides 2^n + 1 and n has exactly k distinct prime factors",
     ["Imo2000P5.exists_dvd_two_pow_add_one"]),
    ("n * 2^n + 1 is not a perfect square", ["UK2024R1P4.not_square_ge_five"]),
    ("product of four elements of a set is a fourth power when all prime factors are small",
     ["Imo1985P4.generalized", "Imo1985P4.imo1985_p4"]),
    ("sum of squares of binomial coefficients raised to an even power divisible by n + 1",
     ["Usa2025P5.dvd_sum_of_even"]),
    ("least possible value of f(1998) where f(n^2 f(m)) = m f(n)^2", ["Imo1998P6.f_1998_ge", "Imo1998P6.imo1998_p6_lb"]),
    ("digit sum of 10^n - 1 - m equals 9n minus the digit sum of m", ["Usa1992P1.lemma4"]),
    ("integer sequence a with sum over j of j * a(j k) equal to zero for every k, nonzero terms",
     ["Usa2012P3.exists_good_seq_of_nine_le"]),
    ("a + b, a + c, a + d, b + c all divide a + b + c + d", ["Imo2011P1.classify"]),
    ("(n + 1)(2n + 1) = 6 m^2 implies n at least 337", ["Usa1986P3.ge_337"]),
]


async def main() -> None:
    work = ROOT / "ingest/work"
    s = work / "serve"
    server = LeanServer(str(work / "served"), str(ROOT / "lean/.lake/build/bin/aquifer-serve"), [
        "--modules", "Mathlib,AquiferServed",
        "--corpus", "compfiles", str(s / "compfiles-keys.ndjson"), str(work / "exports/compfiles/sources.ndjson"),
        "--corpus", "formal-conjectures", str(s / "fc-keys.ndjson"), str(work / "exports/fc/sources.ndjson"),
        "--local", str(s / "served-local.ndjson")])
    idx = NLIndex()
    try:
        await server.request({"op": "ping"})
        t = time.time()
        async with idx.lock:
            await idx.build(server)
        build = time.time() - t
        rows = []
        for q, want in CASES:
            res = await idx.search(server, q, 10)
            names = [r["name"] for r in res]
            rank = next((i + 1 for i, n in enumerate(names) if n in want), None)
            rows.append({"query": q, "expected": want, "rank": rank, "top3": names[:3]})
            print(f"rank {rank}  {q[:70]}  top: {names[:3]}")
        top3 = sum(1 for r in rows if r["rank"] and r["rank"] <= 3)
        top10 = sum(1 for r in rows if r["rank"])
        print(f"index build {build:.1f} s; expected in top 3: {top3}/{len(rows)}, top 10: {top10}/{len(rows)}")
        if len(sys.argv) > 1:
            json.dump({"build_seconds": round(build, 1), "cases": rows}, open(sys.argv[1], "w"), indent=1,
                      ensure_ascii=False)
    finally:
        await server.stop()


asyncio.run(main())
