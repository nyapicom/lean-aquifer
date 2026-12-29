import os
import unittest
from types import SimpleNamespace
from unittest.mock import AsyncMock, patch

from aquifer_mcp import main
from aquifer_mcp.nl import (NLIndex, const_words, formula_share, fts_query, mathlib_doc, name_gloss, name_words,
                            phrase_query, sym_terms)


def page(docs, done=True):
    return {"ok": True, "docs": docs, "next": len(docs), "done": done}


DOCS = [
    {"name": "Imo2017P6.HForm.eval_mul", "type": "(f.mul g).eval x y = f.eval x y * g.eval x y",
     "module": "Compfiles.Imo2017P6", "status": "proved", "doc": "",
     "module_doc": "Find all n such that ...",
     "dep_docs": ["Imo2017P6.HForm: A homogeneous polynomial in two variables with integer coefficients."]},
    {"name": "Usa1986P3.ge_337", "type": "1 < n → (n + 1) * (2 * n + 1) = 6 * m ^ 2 → 337 ≤ n",
     "module": "Compfiles.Usa1986P3", "status": "proved", "doc": "", "module_doc": "", "dep_docs": []},
    {"name": "Erdos1.erdos_1", "type": "∃ C, ...", "module": "FormalConjectures.ErdosProblems.1",
     "status": "unproven", "doc": "A sum-distinct set of naturals has at least ...", "module_doc": "",
     "dep_docs": []},
]


class NLTests(unittest.IsolatedAsyncioTestCase):
    def test_words(self):
        self.assertEqual(name_words("Imo2017P6.HForm.eval_mul"), "imo 2017 p 6 h form hform eval mul")
        # a one-letter prefix is kept joined, and Greek letters are spelled out on both sides
        # (dogfood/log/2026-12-03-erdos50-singular.md friction 6)
        self.assertIn("lintegral", name_words("exists_pos_setLIntegral_lt_of_measure_lt").split())
        self.assertEqual(fts_query("epsilon-δ"), '"epsilon" OR "delta"')
        self.assertEqual(fts_query("The product of the polynomials"), '"product" OR "polynomials"')
        self.assertEqual(fts_query("the a of"), "")
        # Mathlib's abbreviations in names have English words; an en dash joins a phrase
        self.assertIn("square", name_gloss("sq sum le card mul sum sq"))
        self.assertIn("number of elements", name_gloss("sq sum le card mul sum sq"))
        self.assertEqual(phrase_query("Cauchy–Schwarz inequality"), phrase_query("Cauchy-Schwarz inequality"))
        # accented names are words, without their diacritics as in the index (`remove_diacritics`)
        self.assertEqual(fts_query("Füredi, Erdős and Lindström"), '"furedi" OR "erdos" OR "lindstrom"')
        self.assertEqual(phrase_query("Balogh–Füredi–Roy"), '"balogh furedi" OR "furedi roy"')
        # camelCase Lean identifiers in queries split like `name_words` while keeping the whole token
        self.assertEqual(fts_query("padicValNat and Nat.factorization"),
                         '"padicvalnat" OR "padic" OR "val" OR "nat" OR "factorization"')
        self.assertIn("volume", name_gloss("add haar closed ball"))
        self.assertIn("dimension", name_gloss("finrank"))
        self.assertIn("valuation", name_gloss("padic val nat"))

    async def test_definition_docstrings_bridge_own_definitions(self):
        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value=page(DOCS)))
        idx = NLIndex()
        res = await idx.search(lean, "homogeneous polynomials multiplicative evaluation", 3)
        self.assertEqual(res[0]["name"], "Imo2017P6.HForm.eval_mul")
        self.assertEqual(res[0]["import"], "Compfiles.Imo2017P6")
        # a formula in the query is matched through the symbol ranking
        res = await idx.search(lean, "(n + 1)(2n + 1) = 6 m^2", 3)
        self.assertEqual(res[0]["name"], "Usa1986P3.ge_337")
        # unproven statements are found, and can be filtered out
        res = await idx.search(lean, "sum-distinct set", 3)
        self.assertEqual(res[0]["status"], "unproven")
        self.assertEqual(await idx.search(lean, "sum-distinct set of naturals", 3, proved_only=True), [])
        self.assertEqual(lean.request.await_count, 1)  # built once

    async def test_failed_page_is_an_error_and_retried(self):
        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=[{"ok": False, "error": "x"}, page(DOCS)]))
        idx = NLIndex()
        with self.assertRaises(ValueError):
            await idx.search(lean, "polynomial", 1)
        self.assertTrue(await idx.search(lean, "polynomial", 1))

    async def test_tool_query_and_switch(self):
        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value=page(DOCS)))
        with patch.object(main, "lean", lean, create=True), patch.object(main, "nl_index", NLIndex()):
            r = await main.search(query="homogeneous polynomial")
            self.assertTrue(r["ok"])
            self.assertEqual(r["results"][0]["match"], "natural_language")
            with patch.dict(os.environ, {"AQUIFER_NL_SEARCH": "off"}):
                self.assertFalse((await main.search(query="homogeneous polynomial"))["ok"])


MATHLIB = [
    {"name": "Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter", "kind": "theorem",
     "module": "Mathlib.Geometry.Euclidean.Angle.Incenter",
     "doc": "The **incenter-excenter lemma**, **trillium theorem**, **trident lemma** or **south pole theorem**: "
            "given a triangle ABC, suppose the angle bisector from A through the incenter I meets the circumcircle "
            "again at S. Then SB = SI (= SC, by applying this lemma again)."},
    {"name": "Affine.Simplex.southPole", "kind": "definition", "module": "Mathlib.Geometry.Euclidean.Incenter.SouthPole",
     "doc": "The south pole of a simplex with respect to a given vertex is the second intersection with the "
            "circumsphere of the line through that vertex and the incenter."},
]


def mathlib_lean(served=DOCS):
    async def request(req):
        if req["op"] == "nl_page":
            return page(served)
        if req["op"] == "mathlib_doc_page":
            return page(MATHLIB)
        if req["op"] == "decl_brief":
            return {"ok": True, "decls": [{"name": n, "type": "dist (t.southPole i₁) (t.points i₂) = …",
                                           "module": "Mathlib.Geometry.Euclidean.Angle.Incenter",
                                           "kind": "theorem" if "dist" in n else "definition",
                                           **({"axioms": ["propext"], "trust": "L1", "status": "proved"}
                                              if "dist" in n else {})} for n in req["names"]]}
        raise AssertionError(req)
    return SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=request))


class TypeTokenTests(unittest.IsolatedAsyncioTestCase):
    """Q-NL-1, ADR 0023: Mathlib's theorems by the tokens of their type (`typeTokens`)."""
    SUM_RANGE_SUB = {"name": "Finset.sum_range_sub", "module": "Mathlib.Algebra.BigOperators.Basic",
                     "kind": "theorem", "doc": "A telescoping sum along `{0, ..., n - 1}` ...",
                     "tokens": "G AddCommGroup G f ℕ G n ℕ ∑ Finset.range n i f i + 1 - f i = f n - f 0"}
    TOTIENT = {"name": "Nat.totient_mul_prod_primeFactors", "module": "Mathlib.Data.Nat.Totient",
               "kind": "theorem", "tokens": "n ℕ Nat.totient n * ∏ Nat.primeFactors n p p = n * ∏ "
               "Nat.primeFactors n p p - 1"}

    def test_pairs_and_no_brackets(self):
        q = sym_terms("f (i + 1)").split()
        self.assertEqual(len(q), 4 + 3)  # f i + 1 and the pairs "f i", "i +", "+ 1"
        self.assertEqual(sym_terms("f (i + 1)"), sym_terms("f i + 1"))

    def test_formula_share(self):
        self.assertEqual(formula_share("the square of a sum is at most the number of terms"), 0)
        self.assertGreater(formula_share("sum over range of differences f (i + 1) - f i"), 0.5)

    def test_undocumented_theorem_by_name_and_constants(self):
        d = mathlib_doc(self.TOTIENT)
        self.assertEqual(d["words"], "")  # not in the word column: it would crowd the memo out
        self.assertIn("totient", d["type_words"])
        self.assertIn("product", d["type_words"])  # `*` → mul → its gloss
        self.assertEqual(const_words("Nat.primeFactors n * m"), "prime factors mul")

    async def test_formula_finds_the_lemma(self):
        other = {"name": "Finset.card_range", "module": "M", "kind": "theorem", "doc": "",
                 "tokens": "n ℕ # Finset.range n = n"}
        served = [{"name": "Usa1.sum_range_sq", "type": "∑ i ∈ Finset.range n, i ^ 2 = n", "module": "C",
                   "status": "proved", "doc": "", "module_doc": "", "dep_docs": []}]

        async def request(req):
            if req["op"] == "nl_page":
                return page(served)
            if req["op"] == "mathlib_doc_page":
                self.assertTrue(req.get("undocumented"))
                return page([self.SUM_RANGE_SUB, self.TOTIENT, other])
            if req["op"] == "decl_brief":
                return {"ok": True, "decls": [{"name": n, "type": "…", "kind": "theorem", "status": "proved",
                                               "axioms": [], "trust": "L1"} for n in req["names"]]}
            raise AssertionError(req)
        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=request))
        index = NLIndex(mathlib=True)
        res = await index.search(lean, "f (i + 1) - f i", 3)
        self.assertEqual(res[0]["name"], "Finset.sum_range_sub")
        res = await index.search(lean, "totient times product over prime factors", 3)
        self.assertEqual(res[0]["name"], "Nat.totient_mul_prod_primeFactors")

    async def test_undocumented_nm_uses_type_words_and_name_phrases(self):
        haar = {"name": "MeasureTheory.Measure.addHaar_closedBall",
                "module": "Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar", "kind": "theorem",
                "tokens": "E NormedAddCommGroup E FiniteDimensional ℝ E μ MeasureTheory.Measure E "
                          "MeasureTheory.Measure.IsAddHaarMeasure μ x r 0 ≤ r "
                          "μ Metric.closedBall x r = ENNReal.ofReal r ^ Module.finrank ℝ E * μ Metric.ball 0 1"}
        center = {"name": "MeasureTheory.Measure.addHaar_closedBall_center",
                  "module": "Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar", "kind": "theorem",
                  "tokens": "E NormedAddCommGroup E μ MeasureTheory.Measure E "
                            "MeasureTheory.Measure.IsAddHaarMeasure μ x r "
                            "μ Metric.closedBall x r = μ Metric.closedBall 0 r"}
        distractors = [
            {"name": f"Metric.closedBall_prop_{i}", "module": "M", "kind": "theorem",
             "doc": f"Closed ball property {i} with radius r and scaling.",
             "tokens": "x r Metric.closedBall x r"} for i in range(6)
        ]
        padic = {"name": "Nat.padicValNat_def", "module": "Mathlib.Data.Nat.PadicValNat",
                 "kind": "theorem", "tokens": "p n padicValNat p n = multiplicity p n"}

        async def request(req):
            if req["op"] == "nl_page":
                return page([])
            if req["op"] == "mathlib_doc_page":
                return page([haar, center, padic] + distractors)
            if req["op"] == "decl_brief":
                return {"ok": True, "decls": [{"name": n, "type": "…", "kind": "theorem", "status": "proved",
                                               "axioms": [], "trust": "L1"} for n in req["names"]]}
            raise AssertionError(req)
        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=request))
        index = NLIndex(mathlib=True)
        res = [r["name"] for r in await index.search(
            lean, "volume of closed ball scales by radius to the dimension", 5)]
        self.assertIn("MeasureTheory.Measure.addHaar_closedBall", res)
        self.assertLess(res.index("MeasureTheory.Measure.addHaar_closedBall"),
                        res.index("MeasureTheory.Measure.addHaar_closedBall_center")
                        if "MeasureTheory.Measure.addHaar_closedBall_center" in res else 99)
        res2 = [r["name"] for r in await index.search(lean, "padicValNat multiplicity", 3)]
        self.assertEqual(res2[0], "Nat.padicValNat_def")


class MathlibDocTests(unittest.IsolatedAsyncioTestCase):
    async def test_mathlib_docstrings_found_by_the_usual_name(self):
        lean = mathlib_lean()
        res = await NLIndex(mathlib=True).search(
            lean, "circumcenter of incenter and two vertices lies on the circumcircle (incenter-excenter lemma)",
            3, proved_only=True)
        top = res[0]
        self.assertEqual(top["name"], "Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter")
        self.assertEqual((top["corpus"], top["trust"], top["status"]), ("mathlib", "L1", "proved"))
        self.assertTrue(top["type"] and top["axioms"])  # printed when shown
        # a definition is not a proved result
        self.assertNotIn("Affine.Simplex.southPole", [r["name"] for r in res])
        res = await NLIndex(mathlib=True).search(lean, "south pole second intersection circumsphere", 3)
        self.assertIn("Affine.Simplex.southPole", [r["name"] for r in res])

    async def test_off_by_default(self):
        lean = mathlib_lean()
        self.assertEqual(await NLIndex().search(lean, "trillium theorem", 3), [])
        self.assertNotIn("mathlib_doc_page", [c.args[0]["op"] for c in lean.request.await_args_list])

    def test_description_says_so_only_when_enabled(self):
        tool = main.mcp._tool_manager._tools["search"]
        saved = tool.description
        self.assertIn("Mathlib itself is not indexed", saved)
        try:
            main.describe_nl_mathlib()
            self.assertIn('corpus: "mathlib"', tool.description)
            self.assertNotIn("Mathlib itself is not indexed", tool.description)
        finally:
            tool.description = saved


class StripTests(unittest.TestCase):
    def test_no_trace_of_query_when_disabled(self):
        import copy
        tool = main.mcp._tool_manager._tools["search"]
        saved = (main.mcp._mcp_server.instructions, tool.description, copy.deepcopy(tool.parameters))
        try:
            main.strip_nl()
            self.assertNotIn("query", main.mcp._mcp_server.instructions)
            self.assertNotIn("`query`", tool.description)
            self.assertNotIn("query", tool.parameters["properties"])
            self.assertIn("goal", tool.parameters["properties"])
        finally:
            main.mcp._mcp_server.instructions, tool.description, tool.parameters = saved


class DeniedSourceTests(unittest.IsolatedAsyncioTestCase):
    async def test_module_name_of_denied_source_is_not_searchable(self):
        docs = [{"name": "Usa2022P1.exists_transversal", "type": "Usa2022P1.colorCount c = 1", "module": "Compfiles.Usa2022P1",
                 "status": "proved", "doc": "", "module_doc": "", "dep_docs": [], "sources": ["usamo:2022:1"]}]
        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value=page(docs)))
        idx = NLIndex({"usamo:2022:1"})
        self.assertEqual(await idx.search(lean, "Usa2022P1", 3), [])
        self.assertEqual(await idx.search(lean, "usa 2022 p1", 3), [])
        self.assertEqual((await idx.search(lean, "transversal", 3))[0]["name"], "Usa2022P1.exists_transversal")
        self.assertEqual((await NLIndex().search(lean, "Usa2022P1", 3))[0]["name"], "Usa2022P1.exists_transversal")

    async def test_lexical_index_hides_denied_module_names(self):
        from aquifer_mcp.lexical import LexicalIndex
        doc = {"name": "Usa2022P1.exists_transversal", "type": "Usa2022P1.colorCount c = 1",
               "module": "Compfiles.Usa2022P1", "sources": ["usamo:2022:1"]}
        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value={"ok": True, "docs": [doc], "next": 1, "done": True}))
        idx = LexicalIndex()
        idx.denied = {"usamo:2022:1"}
        self.assertEqual(await idx.search(lean, "Usa2022P1", 3, set()), [])
        self.assertTrue(await idx.search(lean, "colorCount", 3, set()))


class CheckByMeaningTests(unittest.IsolatedAsyncioTestCase):
    async def test_failed_check_gets_results_related_to_own_definitions(self):
        check_result = {"ok": True, "passed": False, "messages": [], "decls": [], "open_goals": [
            {"line": 9, "at": "sorry", "goal": "(MM n * MM m) ≤ MM (n + m)",
             "local_constants": [{"name": "MM", "doc": "Homogeneous polynomials of degree n in two variables"}]}]}

        async def request(req):
            return dict(check_result) if req["op"] == "check" else page(DOCS)

        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=request))
        with patch.object(main, "lean", lean, create=True), patch.object(main, "nl_index", NLIndex()), \
                patch.dict(os.environ, {"AQUIFER_NL_SEARCH": "on", "AQUIFER_CHECK_SUGGESTIONS": "on"}):
            r = await main.check("file")
        self.assertNotIn("open_goals", r)
        self.assertEqual(r["related_by_meaning"][0]["line"], 9)
        self.assertEqual(r["related_by_meaning"][0]["results"][0]["name"], "Imo2017P6.HForm.eval_mul")

    async def test_failed_tactic_gets_no_related_results(self):
        check_result = {"ok": True, "passed": False, "messages": [], "decls": [], "open_goals": [
            {"line": 9, "at": "error", "goal": "(MM n * MM m) ≤ MM (n + m)",
             "local_constants": [{"name": "MM", "doc": "Homogeneous polynomials of degree n in two variables"}]}]}

        async def request(req):
            return dict(check_result) if req["op"] == "check" else page(DOCS)

        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=request))
        with patch.object(main, "lean", lean, create=True), patch.object(main, "nl_index", NLIndex()), \
                patch.dict(os.environ, {"AQUIFER_NL_SEARCH": "on", "AQUIFER_CHECK_SUGGESTIONS": "on"}):
            r = await main.check("file")
        self.assertNotIn("related_by_meaning", r)

    async def test_summaries_are_searchable(self):
        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value=page(DOCS)))
        idx = NLIndex(summaries={"Usa1986P3.ge_337": "A lower bound for n when (n+1)(2n+1)/6 is a perfect square."})
        r = await idx.search(lean, "lower bound perfect square", 1)
        self.assertEqual(r[0]["name"], "Usa1986P3.ge_337")
        self.assertTrue(r[0]["about_is_ai_summary"])


class UsesTests(unittest.IsolatedAsyncioTestCase):
    async def test_use_case_queries_and_names_are_searchable(self):
        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value=page(DOCS)))
        idx = NLIndex(summaries={"Usa1986P3.ge_337": {
            "summary": "A lower bound on n.", "uses": ["bound n from below when a ratio is a square"],
            "names": ["square pyramidal ratio"]}})
        self.assertEqual((await idx.search(lean, "pyramidal", 1))[0]["name"], "Usa1986P3.ge_337")
        self.assertEqual((await idx.search(lean, "ratio is a square", 1))[0]["name"], "Usa1986P3.ge_337")

    async def test_competition_names_removed_from_hidden_descriptions(self):
        from aquifer_mcp.nl import hide_denied
        docs = [{"name": "Usa2025P6.main", "type": "True", "module": "Compfiles.Usa2025P6", "status": "proved",
                 "doc": "", "module_doc": "", "dep_docs": [], "sources": ["usamo:2025:6"]}]
        idx = NLIndex(summaries={"Usa2025P6.main": {"summary": "cake cutting", "uses": [], "names": ["USAMO 2025 Problem 6"]}})
        idx.load(hide_denied(docs, {"usamo:2025:6"}))
        self.assertEqual(await idx.search(None, "USAMO", 3), [])
        self.assertTrue(await idx.search(None, "cake cutting", 3))


class MemoAndAliasTests(unittest.IsolatedAsyncioTestCase):
    async def test_memo_entry_is_not_buried_and_aliases_are_not_indexed(self):
        from aquifer_mcp.nl import is_alias
        memo = {"name": "AquiferMemo.exists_plane_coords", "type": "...", "module": "AquiferMemo.Plane",
                "corpus": "memo", "status": "proved", "module_doc": "", "dep_docs": [],
                "doc": "In a two-dimensional real inner product space, every unit vector has a unit vector "
                       "orthogonal to it, and the two are coordinates: every vector is a combination of them. "
                       "Use it to turn a plane geometry problem into coordinates."}
        short = [{"name": f"Orthonormal.inner_{i}", "type": "", "module": "M", "corpus": "compfiles",
                  "status": "proved", "module_doc": "", "dep_docs": [],
                  "doc": "Inner product of combinations of orthonormal vectors."} for i in range(6)]
        idx = NLIndex()
        idx.load(DOCS + short + [memo])
        res = await idx.search(None, "coordinates in a two-dimensional plane: orthonormal vectors, "
                                     "every vector is a combination of two orthonormal vectors", 5)
        self.assertIn("AquiferMemo.exists_plane_coords", [r["name"] for r in res][:3])
        # without a memo the extra term is absent: an unrelated query gives no memo
        res = await idx.search(None, "lower bound perfect square", 3)
        self.assertNotIn("AquiferMemo.exists_plane_coords", [r["name"] for r in res][:1])
        self.assertTrue(is_alias({"doc": "**Alias** of `SetSemiring.ofSet_empty`."}))
        self.assertFalse(is_alias({"doc": "The orthocenter lies in the altitudes."}))

    async def test_explicit_memo_import_reaches_beyond_the_global_word_pool(self):
        memo = {"name": "AquiferMemo.longFact", "module": "AquiferMemo.Graph",
                "corpus": "memo", "status": "proved",
                "doc": "The two disjoint parts come from splitting a finite set into blocks; "
                       "each block has a specified cardinality and all blocks are subsets of the set."}
        other = {"name": "Other.disjoint_parts", "corpus": "compfiles", "status": "proved",
                 "doc": "Disjoint parts."}
        idx = NLIndex()
        idx.load([other, memo])
        with patch("aquifer_mcp.nl.MEMO_POOL", 1):
            query = "disjoint parts"
            ordinary = await idx.search(None, query, 1, parts=("words",))
            preferred = await idx.search(None, query, 1, parts=("words",), imports=[memo["module"]])
        self.assertEqual(ordinary[0]["name"], other["name"])
        self.assertEqual(preferred[0]["name"], memo["name"])

    def test_goal_query_leaves_out_namespaces(self):
        from aquifer_mcp.nl import goal_query
        q = goal_query({"goal": "⊢ ∃ q ∈ Q, 2 ^ k % q = 1",
                        "local_constants": [{"name": "Erdos16VariantDogfood.Q", "doc": "The six primes."}]})
        self.assertNotIn("erdos", q)
        self.assertIn("The six primes.", q)

    async def test_memo_boost_ignores_the_shared_module_header(self):
        # every entry of a memo file shares its header; a query naming another Erdős problem
        # must not raise an entry that matches only the header (search regression, 2026-12-02)
        header = "Memo entries on Sidon sets (Aquifer dogfooding). From the proofs of Erdős 30 variants."
        memo = {"name": "AquiferMemo.max_sub_sq_le_of_le", "type": "y ≤ r → max 0 (c - r) ^ 2 ≤ (y - c) ^ 2",
                "module": "AquiferMemo.Sidon", "corpus": "memo", "status": "proved",
                "module_doc": header, "dep_docs": [], "doc": "If y ≤ r, then the positive part squared is smaller."}
        other = [{"name": f"Covering.prime_{i}", "type": "", "module": "M", "corpus": "compfiles",
                  "status": "proved", "module_doc": "", "dep_docs": [],
                  "doc": "Erdős covering systems of congruences with six primes."} for i in range(3)]
        idx = NLIndex()
        idx.load(DOCS + other + [memo])
        res = [r["name"] for r in await idx.search(None, "erdos 16 variant dogfooding six primes of the covering", 5)]
        self.assertNotEqual(res[0], "AquiferMemo.max_sub_sq_le_of_le")
        self.assertLess(res.index("Covering.prime_0"), res.index("AquiferMemo.max_sub_sq_le_of_le")
                        if "AquiferMemo.max_sub_sq_le_of_le" in res else 99)
        # an entry whose own text shares one word of the query ("prime") is not raised either
        one = dict(memo, name="AquiferMemo.exists_sidon_card_prime", module_doc="",
                   doc="For every prime p there is a Sidon set of p naturals below p^2 - 1.")
        idx.load(DOCS + other + [one])
        res = [r["name"] for r in await idx.search(None, "erdos 16 variant six primes of the covering", 5)]
        self.assertEqual(res[:3], ["Covering.prime_0", "Covering.prime_1", "Covering.prime_2"])

    async def test_memo_boost_requires_idf_coverage(self):
        # Generic/high-DF words shared across many docs must not boost an off-topic memo above
        # a Mathlib theorem matching the query's rare/specific terms, while a genuine memo
        # covering the specific terms still gets boosted.
        filler = [
            {"name": f"Filler.gen_{i}", "corpus": "compfiles", "status": "proved", "module": "M",
             "doc": "Finite set property over intervals equals product with epsilon, delta, and prime factors."}
            for i in range(25)
        ]
        mathlib_measure = {
            "name": "MeasureTheory.exists_pos_setLIntegral_lt_of_measure_lt",
            "corpus": "compfiles", "status": "proved", "module": "Mathlib.MeasureTheory.Integral",
            "doc": "Absolutely continuous finite measure of a set in terms of epsilon and delta.",
        }
        generic_memo = {
            "name": "AquiferMemo.flatten_translate",
            "corpus": "memo", "status": "proved", "module": "AquiferMemo.Plane",
            "doc": "Affine flattening of any finite set with pairwise slopes within epsilon and delta.",
        }
        mathlib_totient = {
            "name": "Nat.totient_mul_prod_primeFactors",
            "corpus": "compfiles", "status": "proved", "module": "Mathlib.Data.Nat.Totient",
            "doc": "Totient formula as a product over prime factors.",
        }
        generic_nt_memo = {
            "name": "AquiferMemo.AnalyticNT.sum_Icc_card_primeFactors_eq",
            "corpus": "memo", "status": "proved", "module": "AquiferMemo.AnalyticNT",
            "doc": "First moment of prime factors count over finite intervals.",
        }
        specific_totient_memo = {
            "name": "AquiferMemo.totient_eq_mul_prod",
            "corpus": "memo", "status": "proved", "module": "AquiferMemo.Totient",
            "doc": "Euler totient divided by n equals the product over prime factors. "
                   "Longer reusable note describing how to rewrite the ratio cleanly in proofs "
                   "with multiple extra sentences so BM25 length normalization penalizes it.",
        }
        idx = NLIndex()
        idx.load(filler + [mathlib_measure, generic_memo, mathlib_totient, generic_nt_memo])
        res_m = [r["name"] for r in await idx.search(
            None, "absolutely continuous finite measure: Lebesgue measure of a set is small (epsilon delta)", 5)]
        self.assertEqual(res_m[0], "MeasureTheory.exists_pos_setLIntegral_lt_of_measure_lt")
        self.assertNotIn("AquiferMemo.flatten_translate", res_m[:2])

        # (a) Off-topic memo matching only generic "prime"/"factors" does not outrank Mathlib totient
        res_t1 = [r["name"] for r in await idx.search(
            None, "totient of n divided by n equals product over prime factors", 5)]
        self.assertEqual(res_t1[0], "Nat.totient_mul_prod_primeFactors")
        self.assertLess(res_t1.index("Nat.totient_mul_prod_primeFactors"),
                        res_t1.index("AquiferMemo.AnalyticNT.sum_Icc_card_primeFactors_eq")
                        if "AquiferMemo.AnalyticNT.sum_Icc_card_primeFactors_eq" in res_t1 else 99)

        # (b) Genuine memo matching specific query terms ("totient", "divided", "product", "prime", "factors")
        # still receives the boost despite a longer docstring
        idx.load(filler + [mathlib_totient, generic_nt_memo, specific_totient_memo])
        res_t2 = [r["name"] for r in await idx.search(
            None, "totient of n divided by n equals product over prime factors", 5)]
        self.assertIn("AquiferMemo.totient_eq_mul_prod", res_t2[:2])
        self.assertLess(res_t2.index("AquiferMemo.totient_eq_mul_prod"),
                        res_t2.index("AquiferMemo.AnalyticNT.sum_Icc_card_primeFactors_eq")
                        if "AquiferMemo.AnalyticNT.sum_Icc_card_primeFactors_eq" in res_t2 else 99)

    async def test_memo_depth_prefers_higher_coverage_over_raw_bm25(self):
        # Partial-coverage memos with query words in their name and short module docs must not
        # fill all `MEMO_DEPTH` slots ahead of a full-coverage memo with a longer module header.
        mathlib_weighted = [
            {"name": f"Finset.weightedVSub_ex_{i}", "corpus": "compfiles", "status": "proved",
             "module": "Mathlib.LinearAlgebra.AffineSpace.Combination",
             "doc": "A weighted sum may be split into such sums over two subsets."}
            for i in range(5)
        ]
        partial_memos = [
            {"name": f"AquiferMemo.subsetSum_cov_{i}", "corpus": "memo", "status": "proved",
             "module": "AquiferMemo.CompleteSeq", "module_doc": "Complete sequences.",
             "doc": "Subset sums with weights for finset elements: weighted subset sum extension.",
             "type": "∀ (s : Finset ℕ), True"}
            for i in range(3)
        ]
        full_memo = {
            "name": "AquiferMemo.sum_wt", "corpus": "memo", "status": "proved",
            "module": "AquiferMemo.Bernoulli",
            "module_doc": " ".join(["independent bernoulli coordinates random subset expectation"] * 20),
            "doc": "The weighted sum over all subsets of U of p^#S * (1-p)^(#U-#S) is 1.",
            "type": "∀ (U : Finset ℕ), True",
        }
        idx = NLIndex()
        idx.load(mathlib_weighted + partial_memos + [full_memo])
        res = [r["name"] for r in await idx.search(
            None, "weighted sum over subsets of a finset with weight p^|S| (1-p)^(|U|-|S|)", 5)]
        self.assertIn("AquiferMemo.sum_wt", res[:3])

    async def test_imported_scope_keeps_bm25_order_for_multi_clause_queries(self):
        # Imported scope intentionally lowers the coverage floor (`MEMO_MIN_COV`) for multi-clause
        # queries; sorting `imported` strictly by raw coverage must not bury a crisp BM25 match
        # (`cross_eq_sum`) behind imported entries matching more common words of the other clause.
        mathlib_docs = [
            {"name": f"Finset.disjoint_part_{i}", "corpus": "compfiles", "status": "proved",
             "module": "M", "doc": "Disjoint union of parts of given size."}
            for i in range(4)
        ]
        imported_memos = [
            {"name": "AquiferMemo.cross_eq_sum", "corpus": "memo", "status": "proved",
             "module": "AquiferMemo.InducedDensity",
             "doc": "`cross G A B` as the sum over `a ∈ A` of neighbours."},
            {"name": "AquiferMemo.exists_disjoint_parts", "corpus": "memo", "status": "proved",
             "module": "AquiferMemo.InducedFree",
             "doc": "`n` pairwise disjoint subsets of `S`, each of size `t`."},
            {"name": "AquiferMemo.pairs_union", "corpus": "memo", "status": "proved",
             "module": "AquiferMemo.InducedFree",
             "doc": "Pairs in a disjoint union: inside `A`, `B`, and cross pairs."},
            {"name": "AquiferMemo.greedy_embed_or_pair", "corpus": "memo", "status": "proved",
             "module": "AquiferMemo.InducedFree",
             "doc": "Given pairwise disjoint parts of given size, disjoint `A, B` exist."},
            {"name": "AquiferMemo.induced_parts_size", "corpus": "memo", "status": "proved",
             "module": "AquiferMemo.InducedFree",
             "doc": "Disjoint union of parts of given size exists for subsets."},
        ]
        idx = NLIndex()
        idx.load(mathlib_docs + imported_memos)
        res = [r["name"] for r in await idx.search(
            None, "cross G A B over a disjoint union of parts is the sum; exists disjoint parts of given size",
            5, imports=["AquiferMemo.InducedDensity", "AquiferMemo.InducedFree"])]
        self.assertIn("AquiferMemo.cross_eq_sum", res[:5])


class PersistentCacheTests(unittest.IsolatedAsyncioTestCase):
    async def test_persistent_cache_answers_while_lean_busy_and_refreshes_memo_from_disk(self):
        import json
        import os
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            cache_path = os.path.join(tmp, "nl.sqlite")
            memo_root = os.path.join(tmp, "served")
            memo_dir = os.path.join(memo_root, "AquiferMemo")
            os.makedirs(memo_dir)
            memo_file = os.path.join(memo_dir, "SimpleGraph.lean")
            with open(memo_file, "w", encoding="utf-8") as f:
                f.write("import Mathlib\n/-! Graph bounds. -/\nnamespace AquiferMemo\n"
                        "/-- Old graph lemma. -/\ntheorem old_graph_lemma : True := trivial\nend AquiferMemo\n")
            memo_keys = os.path.join(tmp, "memo-keys.ndjson")
            memo_sources = os.path.join(tmp, "memo-sources.ndjson")
            fc_keys = os.path.join(tmp, "fc-keys.ndjson")
            open(fc_keys, "w").write("{}\n")
            with open(memo_keys, "w", encoding="utf-8") as f:
                f.write(json.dumps({"n": ["AquiferMemo", "old_graph_lemma"], "mod": ["AquiferMemo", "SimpleGraph"], "h0": "h0:stmt:111"}) + "\n")
            with open(memo_sources, "w", encoding="utf-8") as f:
                f.write(json.dumps({"n": ["AquiferMemo", "old_graph_lemma"], "role": "memo", "sources": []}) + "\n")

            served = [
                {"name": "Erdos138.monoAP", "id": "v0:stmt:222", "corpus": "formal-conjectures",
                 "module": "FormalConjectures.ErdosProblems.«138»", "role": "problem",
                 "status": "unproven", "trust": "rejected", "axioms": ["sorryAx"],
                 "sources": ["erdos:138"], "type": "True", "doc": "Mono AP", "module_doc": "", "dep_docs": []},
                {"name": "AquiferMemo.old_graph_lemma", "id": "v0:stmt:111", "corpus": "memo",
                 "module": "AquiferMemo.SimpleGraph", "role": "memo", "status": "proved", "trust": "L1",
                 "axioms": ["propext"], "sources": [], "type": "True", "doc": "Old graph lemma.",
                 "module_doc": "Graph bounds.", "dep_docs": []},
            ]
            mathlib_entries = [
                {"name": "Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter",
                 "module": "Mathlib.Geometry.Euclidean.Angle.Incenter", "kind": "theorem",
                 "doc": "Incenter-excenter lemma: circumcenter of incenter and two vertices.",
                 "tokens": "dist southPole"},
                {"name": "Nat.add_comm_extra", "module": "Mathlib.Data.Nat.Basic", "kind": "theorem",
                 "doc": "Extra commutativity for natural addition.", "tokens": "a + b = b + a"},
            ]

            async def warm_req(req):
                if req["op"] == "nl_page":
                    return page(served)
                if req["op"] == "mathlib_doc_page":
                    return page(mathlib_entries)
                if req["op"] == "decl_brief":
                    return {"ok": True, "decls": [{
                        "name": n, "type": "∀ x, True", "module": "Mathlib.Geometry",
                        "kind": "theorem", "axioms": ["propext"], "trust": "L1", "status": "proved",
                    } for n in req["names"]]}
                raise AssertionError(req)

            stamp1 = (1, 1)
            warm_lean = SimpleNamespace(
                watch=[fc_keys, memo_keys],
                _stamp=lambda: stamp1,
                version=stamp1,
                is_busy=lambda **kw: False,
                refresh=AsyncMock(return_value=stamp1),
                request=AsyncMock(side_effect=warm_req),
            )
            idx1 = NLIndex(mathlib=True, cache_path=cache_path)
            idx1.memo_spec = (memo_keys, memo_sources, memo_root)
            try:
                res1 = await idx1.search(warm_lean, "incenter excenter lemma", 3, proved_only=True)
                self.assertEqual(res1[0]["name"], "Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter")
                self.assertEqual(res1[0]["trust"], "L1")
            finally:
                if idx1.db is not None:
                    idx1.db.close()

            # Simulate post-memo_sync.py: memo-keys + SimpleGraph.lean changed while Lean is cold-starting/busy.
            with open(memo_file, "w", encoding="utf-8") as f:
                f.write("import Mathlib\n/-! Graph bounds. -/\nnamespace AquiferMemo\n"
                        "/-- Old graph lemma. -/\ntheorem old_graph_lemma : True := trivial\n"
                        "/-- Moore diameter two upper bound on vertex cardinality. -/\n"
                        "theorem card_le_sq_add_one_of_ediam_le_two : True := trivial\nend AquiferMemo\n")
            with open(memo_keys, "w", encoding="utf-8") as f:
                f.write(json.dumps({"n": ["AquiferMemo", "old_graph_lemma"], "mod": ["AquiferMemo", "SimpleGraph"], "h0": "h0:stmt:111"}) + "\n")
                f.write(json.dumps({"n": ["AquiferMemo", "card_le_sq_add_one_of_ediam_le_two"], "mod": ["AquiferMemo", "SimpleGraph"], "h0": "h0:stmt:333"}) + "\n")
            os.utime(memo_file, (2000000000, 2000000000))
            os.utime(memo_keys, (2000000000, 2000000000))

            stamp2 = (1, 2)
            busy_lean = SimpleNamespace(
                watch=[fc_keys, memo_keys],
                _stamp=lambda: stamp2,
                version=stamp1,
                is_busy=lambda **kw: True,
                refresh=AsyncMock(side_effect=AssertionError("must not call refresh while busy")),
                request=AsyncMock(side_effect=AssertionError("must not call Lean while busy")),
            )
            idx2 = NLIndex(mathlib=True, cache_path=cache_path)
            idx2.memo_spec = (memo_keys, memo_sources, memo_root)
            try:
                # 1. Cached Mathlib query answers with full cached brief
                cached_res = await idx2.search(busy_lean, "incenter excenter lemma", 3, proved_only=True)
                self.assertEqual(cached_res[0]["name"], "Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter")
                self.assertEqual(cached_res[0]["trust"], "L1")
                # 2. Uncached Mathlib query still answers without blocking (trust="unknown")
                uncached_res = await idx2.search(busy_lean, "extra commutativity natural addition", 3, proved_only=True)
                self.assertEqual(uncached_res[0]["name"], "Nat.add_comm_extra")
                self.assertEqual(uncached_res[0]["trust"], "unknown")
                # 3. Newly synced memo entry is searchable immediately from disk
                memo_res = await idx2.search(busy_lean, "Moore diameter two upper bound vertex cardinality", 3, proved_only=True)
                self.assertEqual(memo_res[0]["name"], "AquiferMemo.card_le_sq_add_one_of_ediam_le_two")
                # 4. ensure_served answers immediately while busy
                docs, _ = await idx2.ensure_served(busy_lean, need_db=False)
                self.assertIn("AquiferMemo.card_le_sq_add_one_of_ediam_le_two", {d["name"] for d in docs})
            finally:
                if idx2.served_db is not None and idx2.served_db is not idx2.db:
                    idx2.served_db.close()
                if idx2.db is not None:
                    idx2.db.close()

    async def test_ensure_served_then_full_search_populates_mathlib_cache(self):
        import os
        import sqlite3
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            cache_path = os.path.join(tmp, "nl.sqlite")
            served = [{"name": "Erdos1.p", "id": "v0:stmt:1", "corpus": "formal-conjectures",
                       "module": "M", "role": "problem", "status": "unproven", "trust": "rejected",
                       "axioms": ["sorryAx"], "sources": ["erdos:1"], "type": "True",
                       "doc": "Open problem.", "module_doc": "", "dep_docs": []}]
            mathlib_entries = [{"name": "Mathlib.Foo.bar", "module": "Mathlib.Foo", "kind": "theorem",
                                "doc": "Foo bar theorem.", "tokens": "True"}]
            lean = SimpleNamespace(
                _stamp=lambda: ("v1",),
                version=("v1",),
                is_busy=lambda **kw: False,
                refresh=AsyncMock(return_value=("v1",)),
                request=AsyncMock(side_effect=lambda req: page(served) if req["op"] == "nl_page"
                                  else page(mathlib_entries) if req["op"] == "mathlib_doc_page"
                                  else {"ok": True, "decls": [{"name": n, "type": "True", "trust": "L1",
                                                               "axioms": [], "status": "proved"} for n in req["names"]]}),
            )
            idx1 = NLIndex(mathlib=True, cache_path=cache_path)
            try:
                docs, _ = await idx1.ensure_served(lean, need_db=False)
                self.assertEqual(len(docs), 1)
                res = await idx1.search(lean, "foo bar theorem", 3, proved_only=True)
                self.assertEqual(res[0]["name"], "Mathlib.Foo.bar")
            finally:
                if idx1.served_db is not None and idx1.served_db is not idx1.db:
                    idx1.served_db.close()
                if idx1.db is not None:
                    idx1.db.close()

            busy_lean = SimpleNamespace(
                _stamp=lambda: ("v1",),
                version=("v1",),
                is_busy=lambda **kw: True,
                refresh=AsyncMock(side_effect=AssertionError("must not refresh")),
                request=AsyncMock(side_effect=AssertionError("must not request")),
            )
            idx2 = NLIndex(mathlib=True, cache_path=cache_path)
            try:
                res2 = await idx2.search(busy_lean, "foo bar theorem", 3, proved_only=True)
                self.assertEqual(res2[0]["name"], "Mathlib.Foo.bar")
                self.assertEqual(res2[0]["trust"], "L1")
                if sqlite3.sqlite_version_info >= (3, 43, 0):
                    tables = {
                        r[0] for r in idx2.db.execute("SELECT name FROM sqlite_master WHERE type='table'")
                    }
                    self.assertNotIn("sym_content", tables)
                    self.assertNotIn("nl_content", tables)
                    self.assertNotIn("nm_content", tables)
            finally:
                if idx2.served_db is not None and idx2.served_db is not idx2.db:
                    idx2.served_db.close()
                if idx2.db is not None:
                    idx2.db.close()
