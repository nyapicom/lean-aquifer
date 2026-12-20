import json
import os
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import AsyncMock, patch

from aquifer_mcp import main, nl, prior_art as pa, targets


def _doc(name, *, corpus="formal-conjectures", module=None, status="unproven", sources=None,
         doc="", typ="Prop", axioms=None, dep_docs=None):
    return {
        "name": name,
        "id": f"v0:stmt:{name}",
        "corpus": corpus,
        "module": module or name.split(".")[0],
        "role": "problem" if corpus == "formal-conjectures" else "memo",
        "status": status,
        "trust": "rejected" if status == "unproven" else "L1",
        "axioms": axioms if axioms is not None else (["propext", "sorryAx"] if status == "unproven" else ["propext"]),
        "sources": sources or [],
        "type": typ,
        "doc": doc,
        "module_doc": "",
        "dep_docs": dep_docs or [],
    }


class TargetParseTests(unittest.TestCase):
    def test_parse_unproven_source(self):
        self.assertEqual(targets.parse_unproven_source("erdos:unproven"), {"min_num": 1, "max_num": None})
        self.assertEqual(targets.parse_unproven_source("erdos:unproven:91"), {"min_num": 91, "max_num": None})
        self.assertEqual(targets.parse_unproven_source("erdos:unproven:91..100"), {"min_num": 91, "max_num": 100})
        self.assertIsNone(targets.parse_unproven_source("erdos:91"))
        self.assertIn("error", targets.parse_unproven_source("erdos:unproven:abc"))
        self.assertIn("error", targets.parse_unproven_source("erdos:unproven:100..90"))

    def test_parse_memo_targets_source(self):
        self.assertEqual(targets.parse_memo_targets_source("memo:targets"),
                         {"topic": None, "min_num": None, "max_num": None})
        self.assertEqual(targets.parse_memo_targets_source("memo:targets:Sidon"),
                         {"topic": "Sidon", "min_num": None, "max_num": None})
        self.assertEqual(targets.parse_memo_targets_source("memo:targets:91"),
                         {"topic": None, "min_num": 91, "max_num": None})
        self.assertEqual(targets.parse_memo_targets_source("memo:targets:91..400"),
                         {"topic": None, "min_num": 91, "max_num": 400})
        self.assertEqual(targets.parse_memo_targets_source("memo:targets:Sidon:91"),
                         {"topic": "Sidon", "min_num": 91, "max_num": None})
        self.assertEqual(targets.parse_memo_targets_source("memo:targets:Sidon:91..400"),
                         {"topic": "Sidon", "min_num": 91, "max_num": 400})
        self.assertIsNone(targets.parse_memo_targets_source("memo:Sidon"))
        self.assertIn("error", targets.parse_memo_targets_source("memo:targets:Sidon:bad"))
        self.assertIn("error", targets.parse_memo_targets_source("memo:targets:a:b:c"))


class TargetSearchTests(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.memo_root = os.path.join(self.tmp.name, "served")
        os.makedirs(os.path.join(self.memo_root, "AquiferMemo"))
        with open(os.path.join(self.memo_root, "AquiferMemo", "Sidon.lean"), "w") as f:
            f.write("/-\nMemo entries on Sidon sets (Aquifer dogfooding, 2026-12).\n-/\n"
                    "namespace AquiferMemo\n"
                    "/-- Bose-Chowla construction of a Sidon set of size p in [0, p^2 - 1). -/\n"
                    "theorem exists_sidon_card_prime : True := trivial\n"
                    "/-- Upper bound on Sidon set cardinality in [1, N] by sqrt N. -/\n"
                    "theorem sidon_card_le_sqrt_add : True := trivial\n"
                    "end AquiferMemo\n")
        with open(os.path.join(self.memo_root, "AquiferMemo", "Totient.lean"), "w") as f:
            f.write("/-\nMemo entries on the totient ratio φ(n)/n and sieving by finitely many primes.\n-/\n"
                    "namespace AquiferMemo\n"
                    "/-- Density of integers with totient ratio below a threshold. -/\n"
                    "theorem hasDensity_totient_lt : True := trivial\n"
                    "end AquiferMemo\n")
        with open(os.path.join(self.memo_root, "AquiferMemo", "Regularity.lean"), "w") as f:
            f.write("/-\nMemo entries on graph regularity and extremal counting.\n-/\n"
                    "namespace AquiferMemo\n"
                    "/-- Extremal number lower bound for non-bipartite graphs. -/\n"
                    "theorem extremalNumber_ge : True := trivial\n"
                    "end AquiferMemo\n")

        self.work_dir = os.path.join(self.tmp.name, "dogfood")
        os.makedirs(self.work_dir)
        with open(os.path.join(self.work_dir, "Erdos329Lower.lean"), "w") as f:
            f.write("import FormalConjectures.ErdosProblems.«329»\n"
                    "theorem erdos_329_lower_bound : True := trivial\n"
                    "example : type_of% @Erdos329.erdos_329.variants.lower_bound := erdos_329_lower_bound\n")
        with open(os.path.join(self.work_dir, "Erdos94Wip.lean"), "w") as f:
            f.write("import FormalConjectures.ErdosProblems.«94»\n"
                    "theorem wip : True := by sorry\n"
                    "example : type_of% @Erdos94.erdos_94.variants.no_three_on_a_line := wip\n")

        self.prior_index = os.path.join(self.tmp.name, "prior-art.ndjson")
        with open(self.prior_index, "w") as f:
            f.write(json.dumps({"problem": "erdos:92", "repo": "plby/lean-proofs",
                                "url": "https://github.com/plby/lean-proofs/blob/HEAD/Erdos92.lean"}) + "\n")

        self.pa = pa.PriorArt()
        self.pa.work_dir = self.work_dir
        self.pa.index_path = self.prior_index

        self.docs = [
            _doc("Erdos90.erdos_90", module="FormalConjectures.ErdosProblems.«90»",
                 sources=["erdos:90"], doc="Unit distances in the plane."),
            _doc("Erdos91.erdos_91.variants.three", module="FormalConjectures.ErdosProblems.«91»",
                 sources=["erdos:91"], doc="Equilateral triangle case n=3."),
            _doc("Erdos91.erdos_91.variants.five", module="FormalConjectures.ErdosProblems.«91»",
                 sources=["erdos:91"], doc="The case n=5 is unique (the regular pentagon)."),
            _doc("Erdos91.erdos_91", module="FormalConjectures.ErdosProblems.«91»",
                 sources=["erdos:91"], doc="Open conjecture for large n."),
            _doc("Erdos92.erdos_92.variants.weak", module="FormalConjectures.ErdosProblems.«92»",
                 sources=["erdos:92"], doc="Weak equidistant points bound."),
            _doc("Erdos93.erdos_93", module="FormalConjectures.ErdosProblems.«93»",
                 sources=["erdos:93"], status="proved", doc="Already proved in served."),
            _doc("Erdos94.erdos_94.variants.no_three_on_a_line", module="FormalConjectures.ErdosProblems.«94»",
                 sources=["erdos:94"], doc="No three points on a line."),
            _doc("Erdos156.erdos_156.variants.greedy", module="FormalConjectures.ErdosProblems.«156»",
                 sources=["erdos:156"], doc="Maximal Sidon set in [1, N] of size at least c N^(1/3).",
                 typ="∃ A : Set ℕ, IsSidon A"),
            _doc("Erdos329.erdos_329.variants.lower_bound", module="FormalConjectures.ErdosProblems.«329»",
                 sources=["erdos:329"], doc="There exists a Sidon set A with upper density at least 1/2.",
                 typ="∃ A : Set ℕ, IsSidon A ∧ sidonUpperDensity A ≥ 1 / 2"),
            _doc("Erdos329.erdos_329.variants.kruckeberg_1961", module="FormalConjectures.ErdosProblems.«329»",
                 sources=["erdos:329"], doc="Kruckeberg proved a Sidon set with sqrt density at least 1/sqrt(2).",
                 typ="∃ A : Set ℕ, IsSidon A"),
            _doc("Erdos416.erdos_416.variants.Erdos", module="FormalConjectures.ErdosProblems.«416»",
                 sources=["erdos:416"], doc="Values of Euler's totient function phi(n) have density zero.",
                 typ="Nat.totient = Nat.totient"),
            _doc("AquiferMemo.exists_sidon_card_prime", corpus="memo", module="AquiferMemo.Sidon",
                 status="proved", doc="Bose-Chowla construction of a Sidon set of size p.",
                 typ="∀ p, IsSidon S"),
            _doc("AquiferMemo.sidon_card_le_sqrt_add", corpus="memo", module="AquiferMemo.Sidon",
                 status="proved", doc="Upper bound on Sidon set cardinality in [1, N] by sqrt N.",
                 typ="IsSidon A → card ≤ Real.sqrt N"),
            _doc("AquiferMemo.hasDensity_totient_lt", corpus="memo", module="AquiferMemo.Totient",
                 status="proved", doc="Natural density of integers with totient ratio phi(n)/n < c.",
                 typ="Nat.totient n"),
            _doc("AquiferMemo.extremalNumber_ge", corpus="memo", module="AquiferMemo.Regularity",
                 status="proved", doc="Extremal number lower bound for non-bipartite graphs.",
                 typ="SimpleGraph V"),
        ]
        self.categories = {
            "Erdos90.erdos_90": "research solved",
            "Erdos91.erdos_91.variants.three": "research solved",
            "Erdos91.erdos_91.variants.five": "research solved",
            "Erdos91.erdos_91": "research open",
            "Erdos92.erdos_92.variants.weak": "research solved",
            "Erdos93.erdos_93": "research solved",
            "Erdos94.erdos_94.variants.no_three_on_a_line": "research solved",
            "Erdos156.erdos_156.variants.greedy": "research solved",
            "Erdos329.erdos_329.variants.lower_bound": "research solved",
            "Erdos329.erdos_329.variants.kruckeberg_1961": "research solved",
            "Erdos416.erdos_416.variants.Erdos": "research solved",
        }
        self.external_proofs = {
            "Erdos91.erdos_91.variants.three": [{"kind": "lean4", "link": "https://example.com/91"}],
        }

        async def fake_request(req):
            if req["op"] == "nl_page":
                return {"ok": True, "docs": self.docs, "next": len(self.docs), "done": True}
            raise AssertionError(f"unexpected op {req['op']}")

        self.server = SimpleNamespace(refresh=AsyncMock(return_value=("v1",)),
                                      request=AsyncMock(side_effect=fake_request))
        self.idx = nl.NLIndex(mathlib=True)

    def tearDown(self):
        if self.idx.served_db is not None and self.idx.served_db is not self.idx.db:
            self.idx.served_db.close()
        if self.idx.db is not None:
            self.idx.db.close()
        self.tmp.cleanup()

    def _patches(self):
        return (
            patch.object(main, "lean", self.server, create=True),
            patch.object(main, "nl_index", self.idx),
            patch.object(main, "categories", self.categories),
            patch.object(main, "external_proofs", self.external_proofs),
            patch.object(main, "prior_art", self.pa),
            patch.object(main, "source_roots", {"memo": self.memo_root}),
        )

    async def test_erdos_unproven_lists_in_number_order_and_skips_solved(self):
        with self._patches()[0], self._patches()[1], self._patches()[2], \
                self._patches()[3], self._patches()[4], self._patches()[5]:
            r = await main.search(source="erdos:unproven:91", limit=20)
        self.assertTrue(r["ok"], r)
        names = [s["name"] for s in r["statements"]]
        # Skips erdos:90 (<91), 91.three (external_proof), 91 main (research open), 93 (proved), 329.lower_bound (sorry-free work_proof)
        self.assertEqual(names, [
            "Erdos91.erdos_91.variants.five",
            "Erdos92.erdos_92.variants.weak",
            "Erdos94.erdos_94.variants.no_three_on_a_line",
            "Erdos156.erdos_156.variants.greedy",
            "Erdos329.erdos_329.variants.kruckeberg_1961",
            "Erdos416.erdos_416.variants.Erdos",
        ])
        self.assertEqual(r["skipped_work_proof"], 1)
        self.assertEqual(r["statements"][0]["siblings"], {"external_proof": 1})
        self.assertEqual(r["statements"][1]["repos"], ["plby/lean-proofs"])
        self.assertIn("(sorry)", r["statements"][2]["work_proof"])
        self.assertEqual(r["statements"][4]["siblings"], {"work_proof": 1})
        self.assertIn("axiom_sets", r)
        # Mathlib catalog was not fetched for target exploration
        ops = [c.args[0]["op"] for c in self.server.request.call_args_list]
        self.assertEqual(ops, ["nl_page"])

    async def test_erdos_unproven_detail_includes_work_proof_and_paging(self):
        with self._patches()[0], self._patches()[1], self._patches()[2], \
                self._patches()[3], self._patches()[4], self._patches()[5]:
            p1 = await main.search(source="erdos:unproven:91..329", limit=2, detail=True)
            p2 = await main.search(source="erdos:unproven:91..329", limit=10, offset=p1["next_offset"], detail=True)
            open_only = await main.search(source="erdos:unproven:91", category="research open")
        self.assertTrue(p1["ok"])
        self.assertEqual(p1["total"], 6)  # includes Erdos329.lower_bound
        self.assertEqual(p1["next_offset"], 2)
        self.assertEqual(p1["next_source"], "erdos:unproven:94")
        all_rows = p1["statements"] + p2["statements"]
        lower = next(s for s in all_rows if s["name"] == "Erdos329.erdos_329.variants.lower_bound")
        self.assertEqual(lower["work_proof"], "dogfood/Erdos329Lower.lean")
        self.assertIn("sidonUpperDensity", lower["type"])
        self.assertNotIn("siblings", lower)  # does not double-count itself
        self.assertEqual([s["name"] for s in open_only["statements"]], ["Erdos91.erdos_91"])

    async def test_memo_targets_by_topic_and_all_topics(self):
        with self._patches()[0], self._patches()[1], self._patches()[2], \
                self._patches()[3], self._patches()[4], self._patches()[5]:
            sidon = await main.search(source="memo:targets:sidon", limit=10)
            sidon_detail = await main.search(source="memo:targets:Sidon", limit=10, detail=True)
            all_num = await main.search(source="memo:targets:91", limit=10)
            bad = await main.search(source="memo:targets:NoSuchTopic")
        self.assertTrue(sidon["ok"], sidon)
        self.assertEqual(sidon["topic"], "Sidon")
        self.assertEqual(sidon["skipped_work_proof"], 1)
        sidon_names = [s["name"] for s in sidon["statements"]]
        self.assertIn("Erdos329.erdos_329.variants.kruckeberg_1961", sidon_names)
        self.assertIn("Erdos156.erdos_156.variants.greedy", sidon_names)
        self.assertNotIn("Erdos329.erdos_329.variants.lower_bound", sidon_names)
        for s in sidon["statements"]:
            self.assertEqual(s["memo_topics"], ["Sidon"])
            self.assertTrue(s.get("memo_lemmas"))

        # With detail=True, Erdos329.variants.lower_bound is included with its work_proof
        detail_names = [s["name"] for s in sidon_detail["statements"]]
        self.assertIn("Erdos329.erdos_329.variants.lower_bound", detail_names)

        # All topics in number order from 91: Sidon (156, 329) and Totient (416), NOT Regularity on "regular pentagon" (91)
        self.assertEqual(all_num["order"], "number")
        all_names = [s["name"] for s in all_num["statements"]]
        self.assertEqual(all_names, [
            "Erdos156.erdos_156.variants.greedy",
            "Erdos329.erdos_329.variants.kruckeberg_1961",
            "Erdos416.erdos_416.variants.Erdos",
        ])
        self.assertNotIn("Erdos91.erdos_91.variants.five", all_names)
        self.assertIn("Sidon", all_num["topics_matched"])
        self.assertIn("Totient", all_num["topics_matched"])

        self.assertFalse(bad["ok"])
        self.assertIn("Sidon", bad["topics"])

    async def test_query_with_category_and_unproven_only(self):
        with self._patches()[0], self._patches()[1], self._patches()[2], \
                self._patches()[3], self._patches()[4], self._patches()[5]:
            r = await main.search(query="Sidon set", category="research solved", unproven_only=True, limit=10)
            both = await main.search(query="Sidon set", proved_only=True, unproven_only=True)
        self.assertTrue(r["ok"], r)
        names = [x["name"] for x in r["results"]]
        self.assertIn("Erdos156.erdos_156.variants.greedy", names)
        self.assertIn("Erdos329.erdos_329.variants.kruckeberg_1961", names)
        # Memo proved lemmas are excluded
        self.assertFalse(any(n.startswith("AquiferMemo.") for n in names))
        self.assertFalse(both["ok"])
        self.assertIn("both", both["error"])

    async def test_erdos_unproven_preserves_file_order_within_problem(self):
        # Erdős 91 Plan 2: statements in the same file must follow declaration order (`five`, `eight`, `nine`),
        # not alphabetical order (`eight`, `five`, `nine`).
        fc_root = os.path.join(self.tmp.name, "fc")
        path = os.path.join(fc_root, "FormalConjectures", "ErdosProblems", "91.lean")
        os.makedirs(os.path.dirname(path))
        with open(path, "w") as f:
            f.write(
                "namespace Erdos91\n"
                "problem erdos_91.variants.five : True := sorry\n"
                "problem erdos_91.variants.eight : True := sorry\n"
                "problem erdos_91.variants.nine : True := sorry\n"
                "end Erdos91\n"
            )
        extra_docs = [
            # Intentionally unsorted (alphabetical) in catalog to verify source-file ordering takes precedence.
            _doc("Erdos91.erdos_91.variants.eight", module="FormalConjectures.ErdosProblems.«91»",
                 sources=["erdos:91"], doc="n = 8."),
            _doc("Erdos91.erdos_91.variants.nine", module="FormalConjectures.ErdosProblems.«91»",
                 sources=["erdos:91"], doc="n = 9."),
        ]
        self.docs.extend(extra_docs)
        self.categories["Erdos91.erdos_91.variants.eight"] = "research solved"
        self.categories["Erdos91.erdos_91.variants.nine"] = "research solved"

        with self._patches()[0], self._patches()[1], self._patches()[2], \
                self._patches()[3], self._patches()[4], \
                patch.object(main, "source_roots", {"memo": self.memo_root, "formal-conjectures": fc_root}):
            r = await main.search(source="erdos:unproven:91..91", limit=10)
            p1 = await main.search(source="erdos:unproven:91..92", limit=2)
            p2 = await main.search(source="erdos:unproven:91..92", limit=2, offset=2)
        self.assertTrue(r["ok"], r)
        self.assertEqual([s["name"] for s in r["statements"]], [
            "Erdos91.erdos_91.variants.five",
            "Erdos91.erdos_91.variants.eight",
            "Erdos91.erdos_91.variants.nine",
        ])
        self.assertEqual([s["name"] for s in p1["statements"]], [
            "Erdos91.erdos_91.variants.five",
            "Erdos91.erdos_91.variants.eight",
        ])
        self.assertNotIn("next_source", p1)  # page 2 still starts in erdos:91
        self.assertEqual([s["name"] for s in p2["statements"]], [
            "Erdos91.erdos_91.variants.nine",
            "Erdos92.erdos_92.variants.weak",
        ])

    async def test_memo_targets_suppresses_broad_single_word_hits(self):
        # (a) Broad words in topic headers (complex/analysis/potential/estimates) do not trigger
        # single-word false positives; broad-only topics without phrases require >=2 word hits.
        with open(os.path.join(self.memo_root, "AquiferMemo", "ComplexAnalysis.lean"), "w") as f:
            f.write("/-\nMemo entries on complex analysis and 2D potential estimates.\n-/\n"
                    "namespace AquiferMemo\n"
                    "theorem radial_push_outer : True := trivial\n"
                    "theorem radial_rearrangement : True := trivial\n"
                    "theorem holomorphic_log_ball : True := trivial\n"
                    "end AquiferMemo\n")
        with open(os.path.join(self.memo_root, "AquiferMemo", "Counting.lean"), "w") as f:
            f.write("/-\nMemo entries on counting and averages.\n-/\n"
                    "namespace AquiferMemo\n"
                    "theorem exists_subset_avg : True := trivial\n"
                    "theorem card_lattice_le : True := trivial\n"
                    "theorem sum_sq_sum_eq : True := trivial\n"
                    "end AquiferMemo\n")
        extra_docs = [
            _doc("Misc.tensor_complex_rank", module="FormalConjectures.Misc.Tensor",
                 sources=["arxiv:1"], doc="Maximal rank of a complex cubic tensor."),
            _doc("Misc.maxwell_potential", module="FormalConjectures.Misc.Maxwell",
                 sources=["arxiv:2"], doc="Potential of five point charges in R^3."),
            _doc("Misc.volume_estimates", module="FormalConjectures.Misc.Kakeya",
                 sources=["arxiv:3"], doc="Volume estimates for convex sets."),
            _doc("Misc.complex_analysis_thm", module="FormalConjectures.Misc.CA",
                 sources=["arxiv:4"], doc="A problem in complex analysis on the unit disc."),
            _doc("Misc.only_averages", module="FormalConjectures.Misc.Avg",
                 sources=["arxiv:5"], doc="Graphs with large average degree."),
            _doc("Misc.counting_and_averages", module="FormalConjectures.Misc.CountAvg",
                 sources=["arxiv:6"], doc="Counting lattice points using averages."),
            _doc("AquiferMemo.radial_push_outer", corpus="memo", module="AquiferMemo.ComplexAnalysis",
                 status="proved", doc="Radial push for holomorphic functions on a ball."),
            _doc("AquiferMemo.exists_subset_avg", corpus="memo", module="AquiferMemo.Counting",
                 status="proved", doc="Counting subset with above-average sum."),
        ]
        self.docs.extend(extra_docs)
        for d in extra_docs:
            if d["corpus"] == "formal-conjectures":
                self.categories[d["name"]] = "research solved"

        with self._patches()[0], self._patches()[1], self._patches()[2], \
                self._patches()[3], self._patches()[4], self._patches()[5]:
            ca = await main.search(source="memo:targets:ComplexAnalysis", limit=20)
            cnt = await main.search(source="memo:targets:Counting", limit=20)
        self.assertTrue(ca["ok"], ca)
        self.assertEqual([s["name"] for s in ca["statements"]], ["Misc.complex_analysis_thm"])
        self.assertTrue(cnt["ok"], cnt)
        self.assertEqual([s["name"] for s in cnt["statements"]], ["Misc.counting_and_averages"])

    async def test_memo_targets_penalizes_external_proof_siblings_and_favors_lemma_overlap(self):
        # (b) Concrete lemma overlap outranks weak multi-topic overlap;
        # (c) modules with siblings.external_proof >= 1 rank below clean files without being dropped.
        with open(os.path.join(self.memo_root, "AquiferMemo", "InducedA.lean"), "w") as f:
            f.write("/-\nMemo entries on induced subgraphs.\n-/\n"
                    "namespace AquiferMemo\n"
                    "theorem induced_helper : True := trivial\n"
                    "end AquiferMemo\n")
        with open(os.path.join(self.memo_root, "AquiferMemo", "InducedB.lean"), "w") as f:
            f.write("/-\nMemo entries on induced copies.\n-/\n"
                    "namespace AquiferMemo\n"
                    "theorem induced_copy_helper : True := trivial\n"
                    "end AquiferMemo\n")
        extra_docs = [
            _doc("Erdos156.erdos_156.variants.ext_sib_proved",
                 module="FormalConjectures.ErdosProblems.«156»",
                 sources=["erdos:156"], status="unproven",
                 doc="Another Sidon set theorem in the same file."),
            _doc("Erdos1191.erdos_1191.variants.clean_sidon",
                 module="FormalConjectures.ErdosProblems.«1191»",
                 sources=["erdos:1191"],
                 doc="Bose-Chowla construction of a Sidon set of size p with sqrt N upper bound.",
                 typ="IsSidon A → card ≤ Real.sqrt N"),
            _doc("Erdos146.erdos_146.variants.ext_target",
                 module="FormalConjectures.ErdosProblems.«146»",
                 sources=["erdos:146"],
                 doc="Sidon set variant in a file with an external proof.",
                 typ="IsSidon A"),
            _doc("Erdos1036.erdos_1036.variants.weak_multi",
                 module="FormalConjectures.ErdosProblems.«1036»",
                 sources=["erdos:1036"],
                 doc="Induced subgraphs and induced copies of trees."),
            _doc("AquiferMemo.induced_helper", corpus="memo", module="AquiferMemo.InducedA",
                 status="proved", doc="Blowup lemma for dense pairs."),
            _doc("AquiferMemo.induced_copy_helper", corpus="memo", module="AquiferMemo.InducedB",
                 status="proved", doc="Counting lemma for blowups."),
        ]
        self.docs.extend(extra_docs)
        for d in extra_docs:
            if d["corpus"] == "formal-conjectures":
                self.categories[d["name"]] = "research solved"
        self.external_proofs["Erdos146.erdos_146.variants.ext_sib"] = [
            {"kind": "lean4", "link": "https://example.com/146"}
        ]
        self.docs.append(_doc("Erdos146.erdos_146.variants.ext_sib",
                              module="FormalConjectures.ErdosProblems.«146»",
                              sources=["erdos:146"], doc="Sibling with external proof."))
        self.categories["Erdos146.erdos_146.variants.ext_sib"] = "research solved"

        with self._patches()[0], self._patches()[1], self._patches()[2], \
                self._patches()[3], self._patches()[4], self._patches()[5]:
            r = await main.search(source="memo:targets", limit=20)
            sidon = await main.search(source="memo:targets:Sidon", limit=20)
        self.assertTrue(r["ok"], r)
        names = [s["name"] for s in r["statements"]]
        self.assertIn("Erdos1191.erdos_1191.variants.clean_sidon", names)
        self.assertIn("Erdos1036.erdos_1036.variants.weak_multi", names)
        self.assertLess(
            names.index("Erdos1191.erdos_1191.variants.clean_sidon"),
            names.index("Erdos1036.erdos_1036.variants.weak_multi"),
        )
        sidon_names = [s["name"] for s in sidon["statements"]]
        self.assertIn("Erdos146.erdos_146.variants.ext_target", sidon_names)
        self.assertLess(
            sidon_names.index("Erdos1191.erdos_1191.variants.clean_sidon"),
            sidon_names.index("Erdos146.erdos_146.variants.ext_target"),
        )


if __name__ == "__main__":
    unittest.main()
