import json
import os
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import AsyncMock, patch

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from aquifer_mcp import main
from aquifer_mcp.catalog import CatalogIndex
from aquifer_mcp.nl import NLIndex
from ingest.external_catalog_sync import parse_lean_file


SAMPLE_LEAN = """/-!
# Sample Sieve Utilities

Basic Selberg sieve and Brun–Titchmarsh bounds.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SampleSieve

/-- Upper bound for the number of primes in an arithmetic progression. -/
theorem brun_titchmarsh_upper (x q : ℕ) (hq : 0 < q) : x ≤ x + q := by
  omega

private lemma helper_internal (n : ℕ) : n = n := rfl

lemma unfinished_bound (n : ℕ) : n ≤ n + 1 := by
  sorry

lemma foo_aux (n : ℕ) : n = n := rfl

/-- Documented definition kept in catalog. -/
def sieveWeight (n : ℕ) : ℕ := n + 1

def undocumentedDef (n : ℕ) : ℕ := n

end SampleSieve
"""

MEGA_LEAN = """import Mathlib.Data.Nat.Prime.Basic

@[megatheorem]
axiom deep_sieve_axiom : True

theorem uses_mega : True := deep_sieve_axiom
"""


class CatalogParserTests(unittest.TestCase):
    def test_parse_filters_private_sorry_aux_and_undocumented_def(self):
        entries, stats = parse_lean_file(
            SAMPLE_LEAN,
            repo="example/sieve",
            commit="0123456789abcdef0123456789abcdef01234567",
            path="Sieve/Basic.lean",
            license_id="Apache-2.0",
            lean_toolchain="leanprover/lean4:v4.36.0",
            topic="Sieve",
            fetched_at="2026-12-19",
        )
        names = [e["name"] for e in entries]
        self.assertEqual(names, ["SampleSieve.brun_titchmarsh_upper", "SampleSieve.sieveWeight"])
        self.assertEqual(stats["skipped_private"], 1)
        self.assertEqual(stats["skipped_sorry"], 1)

        thm = entries[0]
        self.assertEqual(thm["corpus"], "catalog")
        self.assertEqual(thm["status"], "external")
        self.assertEqual(thm["trust"], "unverified")
        self.assertIsNone(thm["axioms"])
        self.assertTrue(thm["mathlib_only"])
        self.assertEqual(thm["license"], "Apache-2.0")
        self.assertIn("Sieve/Basic.lean#L", thm["url"])
        self.assertIn("arithmetic progression", thm["doc"])
        self.assertIn("x ≤ x + q", thm["type"])

    def test_parse_rejects_file_with_axiom_or_megatheorem(self):
        entries, stats = parse_lean_file(
            MEGA_LEAN,
            repo="google-deepmind/formal-papers",
            commit="deadbeef",
            path="PaperLib/NumberTheory/Sieve/Mega.lean",
            license_id="Apache-2.0",
            lean_toolchain="leanprover/lean4:v4.36.0",
            topic="Sieve",
            fetched_at="2026-12-19",
        )
        self.assertEqual(entries, [])
        self.assertEqual(stats["skipped_file_axiom"], 1)


SAMPLE_DOCS = [
    {
        "id": "ext:example/pnt:PNT.Brun:brun_titchmarsh",
        "name": "PNT.brun_titchmarsh",
        "corpus": "catalog",
        "role": "external_theorem",
        "status": "external",
        "trust": "unverified",
        "axioms": None,
        "kind": "theorem",
        "module": "PrimeNumberTheoremAnd.BrunTitchmarsh",
        "type": "(x q : ℝ) : pi_ap x q ≤ 2 * x / (φ q * Real.log (x / q))",
        "doc": "Brun-Titchmarsh upper bound for primes in an arithmetic progression.",
        "module_doc": "Explicit Brun-Titchmarsh inequality.",
        "repo": "AlexKontorovich/PrimeNumberTheoremAnd",
        "commit": "471f10c816abcdef",
        "path": "PrimeNumberTheoremAnd/BrunTitchmarsh.lean",
        "line": 42,
        "url": "https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c816/PrimeNumberTheoremAnd/BrunTitchmarsh.lean#L42",
        "license": "Apache-2.0",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "mathlib_only": True,
        "topic": "AnalyticNT",
        "fetched_at": "2026-12-19",
    },
    {
        "id": "ext:teorth/pfr:PFR.Ruzsa:ruzsa_triangle_inequality",
        "name": "PFR.ruzsa_triangle_inequality",
        "corpus": "catalog",
        "role": "external_theorem",
        "status": "external",
        "trust": "unverified",
        "axioms": None,
        "kind": "theorem",
        "module": "PFR.ForMathlib.Entropy.RuzsaDist",
        "type": "d[X # Z] ≤ d[X # Y] + d[Y # Z]",
        "doc": "The Ruzsa triangle inequality for entropic distance of random variables.",
        "module_doc": "Entropic Ruzsa distance.",
        "repo": "teorth/pfr",
        "commit": "f494b11781abcdef",
        "path": "PFR/ForMathlib/Entropy/RuzsaDist.lean",
        "line": 100,
        "url": "https://github.com/teorth/pfr/blob/f494b11781/PFR/ForMathlib/Entropy/RuzsaDist.lean#L100",
        "license": "Apache-2.0",
        "lean_toolchain": "leanprover/lean4:v4.37.0-rc2",
        "mathlib_only": False,
        "topic": "Entropy",
        "fetched_at": "2026-12-19",
    },
]


class CatalogIndexTests(unittest.IsolatedAsyncioTestCase):
    def test_search_and_min_terms_filter(self):
        idx = CatalogIndex()
        idx.load(SAMPLE_DOCS)
        hits = idx.search("Brun Titchmarsh primes arithmetic progression", limit=3)
        self.assertEqual(len(hits), 1)
        self.assertEqual(hits[0]["name"], "PNT.brun_titchmarsh")
        self.assertEqual(hits[0]["status"], "external")
        self.assertEqual(hits[0]["trust"], "unverified")
        self.assertIsNone(hits[0]["axioms"])
        self.assertTrue(hits[0]["mathlib_only"])

        # A query matching only 1 incidental word out of 3 is filtered out (noise gate).
        self.assertEqual(idx.search("primes elephant xylophone", limit=3), [])

    def test_listing_topics_and_filter(self):
        idx = CatalogIndex()
        idx.load(SAMPLE_DOCS)
        summary = idx.listing("catalog")
        self.assertTrue(summary["ok"])
        self.assertEqual(summary["total"], 2)
        self.assertEqual({t["topic"] for t in summary["topics"]}, {"AnalyticNT", "Entropy"})

        sub = idx.listing("catalog:Entropy", name="triangle", detail=True)
        self.assertEqual(sub["total"], 1)
        self.assertEqual(sub["entries"][0]["name"], "PFR.ruzsa_triangle_inequality")
        self.assertEqual(sub["entries"][0]["commit"], "f494b11781abcdef")

    def test_file_reload_by_mtime(self):
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "catalog.ndjson")
            with open(p, "w", encoding="utf-8") as f:
                f.write(json.dumps(SAMPLE_DOCS[0]) + "\n")
            idx = CatalogIndex(p)
            self.assertEqual(idx.listing("catalog")["total"], 1)
            with open(p, "a", encoding="utf-8") as f:
                f.write(json.dumps(SAMPLE_DOCS[1]) + "\n")
            st = os.stat(p)
            os.utime(p, (st.st_atime + 2, st.st_mtime + 2))
            self.assertEqual(idx.listing("catalog")["total"], 2)

    async def test_mcp_search_keeps_proved_results_separate_and_attaches_external_catalog(self):
        served_docs = [
            {
                "name": "AquiferMemo.Test.dummy_prime",
                "type": "∀ n, n = n",
                "module": "AquiferMemo.Test",
                "corpus": "memo",
                "status": "proved",
                "doc": "Primes in arithmetic progression dummy verified memo.",
                "module_doc": "",
                "dep_docs": [],
            }
        ]
        lean = SimpleNamespace(
            refresh=AsyncMock(return_value=()),
            request=AsyncMock(return_value={"ok": True, "docs": served_docs, "next": 1, "done": True}),
        )
        cat = CatalogIndex()
        cat.load(SAMPLE_DOCS)
        with patch.object(main, "lean", lean, create=True), \
                patch.object(main, "nl_index", NLIndex()), \
                patch.object(main, "catalog_index", cat):
            r = await main.search(query="Brun Titchmarsh primes arithmetic progression", proved_only=True)
            self.assertTrue(r["ok"])
            # Verified results stay strictly proved-only (no external catalog mixed into results)
            self.assertTrue(all(x["status"] == "proved" for x in r["results"]))
            self.assertIn("external_catalog", r)
            self.assertEqual(r["external_catalog"][0]["name"], "PNT.brun_titchmarsh")
            self.assertEqual(r["external_catalog"][0]["status"], "external")

            # Direct source="catalog" works without touching Lean
            c_res = await main.search(source="catalog")
            self.assertTrue(c_res["ok"])
            self.assertEqual(c_res["total"], 2)

            c_sub = await main.search(source="catalog:AnalyticNT", name="brun")
            self.assertTrue(c_sub["ok"])
            self.assertEqual(c_sub["total"], 1)


if __name__ == "__main__":
    unittest.main()
