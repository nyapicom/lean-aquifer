import asyncio
import importlib
import json
import os
import shutil
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import AsyncMock, patch

from aquifer_mcp import main


class ToolTests(unittest.IsolatedAsyncioTestCase):
    async def test_unknown_arguments_are_rejected(self):
        # erdos78 friction 9: `verify(theorem=…)` silently checked the default `task`
        with self.assertRaises(Exception) as cm:
            await main.mcp._tool_manager.call_tool("verify", {"file": "X.lean", "theorem": "foo"})
        self.assertIn("unknown argument(s) theorem; `verify` takes: file, declaration", str(cm.exception))
        self.assertIn("verifyArguments", str(cm.exception))

    async def test_check_suggestions_default_and_opt_out(self):
        server = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value={"ok": True}))
        with patch.object(main, "lean", server, create=True):
            with patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "on", "AQUIFER_NL_SEARCH": "on"}):
                await main.check("source")
                server.request.assert_awaited_with({"op": "check", "file": "source", "suggest": True, "goal_text": True})
                await main.check("source", suggest=False)
                server.request.assert_awaited_with({"op": "check", "file": "source", "suggest": False, "goal_text": False})
            with patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "on", "AQUIFER_NL_SEARCH": "off"}):
                await main.check("source")
                server.request.assert_awaited_with({"op": "check", "file": "source", "suggest": True, "goal_text": False})
            with patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                await main.check("source", suggest=True)
                server.request.assert_awaited_with({"op": "check", "file": "source", "suggest": False, "goal_text": False})

    async def test_check_lists_only_declarations_that_are_not_l1(self):
        decls = [{"name": "a", "trust": "L1", "axioms": ["propext"]},
                 {"name": "b", "trust": "rejected", "axioms": ["sorryAx"]},
                 {"name": "c", "trust": "L1", "axioms": []},
                 {"name": "d", "trust": "rejected", "axioms": ["propext", "Foo.ax"]}]
        server = SimpleNamespace(request=AsyncMock(side_effect=lambda req: {
            "ok": True, "passed": False, "messages": [], "decls": [dict(d) for d in decls]}))
        with patch.object(main, "lean", server, create=True), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
            short = await main.check("source")
            self.assertEqual(short["decls"], [decls[3]])
            self.assertEqual(short["sorry_decls"], ["b"])
            self.assertEqual(short["decl_counts"], {"L1": 2, "rejected": 2})
            full = await main.check("source", details=True)
            self.assertEqual(full["decls"], decls)
            self.assertNotIn("decl_counts", full)

    async def test_check_explains_lost_binder_and_monadic_bind(self):
        messages = [
            {"severity": "error", "text": "Unknown identifier `m`", "earlier_local": "m"},
            {"severity": "error", "text": "Unknown identifier `m`"},
            {"severity": "error", "text": "Application type mismatch\n  #do let a ← s; pure ⇑a"},
            {"severity": "error", "text": "unsolved goals\n⊢ #(image (fun f => f) do\n  let a ← s\n  pure ⇑a) ≤ n"},
        ]
        server = SimpleNamespace(request=AsyncMock(return_value={
            "results": [{"query": "m", "candidates": [{"name": "Green27.m", "type": "Nat"}]}],
        }))
        with patch.object(main, "lean", server, create=True):
            await main.suggest_names({"messages": messages})
        self.assertIn("note_local_scope", messages[0])
        self.assertNotIn("earlier_local", messages[0])
        self.assertNotIn("did_you_mean", messages[0])
        self.assertEqual(messages[1]["did_you_mean"], [{"name": "Green27.m", "type": "Nat"}])
        self.assertIn("monadic bind", messages[2]["note_monadic_bind"])
        self.assertIn("monadic bind", messages[3]["note_monadic_bind"])

    async def test_check_notes_constants_outside_imports(self):
        # dogfood/log/2026-12-03-erdos59-efr.md friction 21
        used = [{"decl": "foo", "name": "Imo2020P4.instFintypeEdgeSetOfFinite", "module": "Compfiles.Imo2020P4"}]
        server = SimpleNamespace(request=AsyncMock(side_effect=lambda req: {
            "ok": True, "passed": True, "messages": [], "decls": [], "uses_outside_imports": used}))
        with patch.object(main, "lean", server, create=True), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
            r = await main.check("source")
            self.assertEqual(r["uses_outside_imports"], used)
            self.assertIn("verify", r["note_outside"])

    async def test_check_counts_style_warnings_instead_of_listing_them(self):
        msgs = [{"severity": "warning", "line": 1, "text": "declaration uses `sorry`"},
                {"severity": "warning", "line": 2, "text": "Unused variable `h`\n\nNote: This linter can be disabled with …"},
                {"severity": "warning", "line": 3, "text": "`dif_pos` has been deprecated: Use `dite_eq_left` instead"},
                {"severity": "warning", "line": 5, "text": "Try this:\n  ∃ x\n\nThe basic `∃` syntax is preferred over `∃ᵉ`."},
                {"severity": "error", "line": 4, "text": "unsolved goals"}]
        server = SimpleNamespace(request=AsyncMock(side_effect=lambda req: {
            "ok": True, "passed": False, "decls": [], "messages": [dict(m) for m in msgs]}))
        with patch.object(main, "lean", server, create=True), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
            short = await main.check("source")
            self.assertEqual(short["messages"], [msgs[4]])
            self.assertEqual(short["style_warnings"], 3)
            self.assertEqual(short["sorry_lines"], [1])  # by line only: `sorry_decls` names them
            full = await main.check("source", details=True)
            self.assertEqual(full["messages"], msgs)
            self.assertNotIn("style_warnings", full)

    async def test_check_lists_style_warnings_one_line_each(self):
        msgs = [{"severity": "warning", "line": 8, "text": "This simp argument is unused:\n  Nat.add_comm\n\nHint: Omit it\n\nNote: This linter can be disabled with …"},
                {"severity": "warning", "line": 9, "text": "`A.b` has been deprecated: Use `A.c` instead"}]
        r = {"messages": [dict(m) for m in msgs]}
        main.compact_messages(r)
        self.assertEqual(r["style"], ["line 8: This simp argument is unused: Nat.add_comm",
                                      "line 9: `A.b` has been deprecated: Use `A.c` instead"])

    def test_check_names_declarations_dropped_by_a_syntax_error(self):
        source = "namespace Foo\ndef good := 1\ntheorem broken : True := by\n  exact (trivial\n" \
                 "private lemma after : True := trivial\nend Foo\n"
        r = {"passed": False, "decls": [{"name": "Foo.good"}, {"name": "Foo.broken"}]}
        main.not_elaborated(r, source)
        self.assertEqual(r["not_elaborated"], [{"name": "after", "line": 5}])
        r = {"passed": False, "decls": [{"name": "Foo.good"}, {"name": "Foo.broken"}, {"name": "Foo.after"}]}
        main.not_elaborated(r, source)
        self.assertNotIn("not_elaborated", r)

    async def test_get_falls_back_to_a_constant_of_the_environment(self):
        root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, root)
        os.makedirs(os.path.join(root, "FC", "ErdosProblems"))
        with open(os.path.join(root, "FC", "ErdosProblems", "53.lean"), "w") as f:
            f.write("namespace Erdos53\n\ndef sumsAndProducts (A : Finset ℤ) : Finset ℤ :=\n  A\n\n"
                    "set_option x false in\ntheorem t : True := trivial\n")

        async def request(req):
            if req["op"] == "get":
                return {"ok": False, "error": "not found"}
            if req["op"] == "names":  # not found: close names (Erdős 79 friction 3)
                return {"results": []}
            self.assertEqual(req["op"], "decl_brief")  # the whole type, not the name search's cut one
            return {"ok": True, "decls": [
                {"name": n, "type": "Finset ℤ → Finset ℤ", "module": "FC.ErdosProblems.«53»", "kind": "definition"}
                for n in req["names"] if n == "Erdos53.sumsAndProducts"]}
        server = SimpleNamespace(request=AsyncMock(side_effect=request), project=root)
        with patch.object(main, "lean", server, create=True), \
                patch.dict(main.source_roots, {"fc": root}, clear=True):
            r = await main.get("Erdos53.sumsAndProducts")
            missing = await main.get("Erdos53.other")
        self.assertEqual(r["source"], "def sumsAndProducts (A : Finset ℤ) : Finset ℤ :=\n  A")
        self.assertFalse(r["stored"])
        self.assertEqual(missing["error"], "not found")

    def test_proof_body_prefers_the_declaration_with_the_full_name(self):
        # erdos70 friction 14: `get("Set.Triplewise")` returned the body of a `Triplewise`
        # outside `namespace Set` that came first in the same file
        root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, root)
        os.makedirs(os.path.join(root, "FC"))
        with open(os.path.join(root, "FC", "T.lean"), "w") as f:
            f.write("def Triplewise (p : Nat → Prop) : Prop :=\n  True\n\n"
                    "namespace Set\n\nsection\nvariable {α : Type}\nend\n\n"
                    "def Triplewise (s : Set α) (p : α → Prop) : Prop :=\n  ∀ x ∈ s, p x\n\n"
                    "end Set\n\ndef _root_.Foo.bar : Nat := 1\n")
        with patch.dict(main.source_roots, {"fc": root}, clear=True):
            self.assertIn("∀ x ∈ s", main.proof_body("fc", "FC.T", "Set.Triplewise"))
            self.assertIn("True", main.proof_body("fc", "FC.T", "Triplewise"))
            self.assertIn("Foo.bar", main.proof_body("fc", "FC.T", "Foo.bar"))

    async def test_name_search_shows_an_exactly_named_deprecated_constant_first(self):
        dep = {"use": "SimpleGraph.cliqueFree_iff_isEmpty_copy_top_fin", "since": "2026-07-04"}

        async def request(req):
            if req["op"] == "decl_brief":
                return {"ok": True, "decls": [{"name": "SimpleGraph.cliqueFree_iff", "type": "T", "module": "M",
                                               "kind": "theorem", "deprecated": dep}]}
            return {"ok": True, "results": [{"query": q, "candidates": [
                {"name": "SimpleGraph.cliqueFree_map_iff", "type": "U", "module": "M"}] if i == 0 else []}
                for i, q in enumerate(req["queries"])]}
        server = SimpleNamespace(request=AsyncMock(side_effect=request))
        with patch.object(main, "lean", server, create=True):
            r = await main.search(name="SimpleGraph.cliqueFree_iff")
        self.assertEqual(r["results"][0], {"name": "SimpleGraph.cliqueFree_iff", "module": "M", "type": "T",
                                           "deprecated": dep})
        self.assertEqual(r["results"][1]["name"], "SimpleGraph.cliqueFree_map_iff")

    async def test_check_suggests_names_for_unknown_identifiers(self):
        async def request(req):
            if req["op"] == "check":
                return {"ok": True, "passed": False, "decls": [], "messages": [
                    {"severity": "error", "line": 3, "text": "Unknown identifier `Nat.Coprime.mul`"},
                    {"severity": "error", "line": 4, "text": "Invalid field `mul`: The environment does not contain `Nat.Coprime.mul`, so …"},
                    {"severity": "error", "line": 5, "text": "type mismatch"}]}
            self.assertEqual(req, {"op": "names", "queries": ["Nat.Coprime.mul"], "limit": 5, "file": "source"})
            return {"ok": True, "results": [{"query": "Nat.Coprime.mul", "candidates": [
                {"name": "Nat.Coprime.mul_right", "type": "…", "module": "Mathlib.X"}]}]}
        server = SimpleNamespace(request=AsyncMock(side_effect=request))
        with patch.object(main, "lean", server, create=True), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
            r = await main.check("source")
        hint = [{"name": "Nat.Coprime.mul_right", "type": "…"}]
        self.assertEqual([m.get("did_you_mean") for m in r["messages"]], [hint, hint, None])

    async def test_check_suggests_variants_of_a_misapplied_constant(self):
        async def request(req):
            if req["op"] == "check":
                return {"ok": True, "passed": False, "decls": [], "messages": [
                    {"severity": "error", "line": 3, "text": "Function expected at\n  Finset.prod_le_one ?m.34\nbut this term has type\n  …"},
                    {"severity": "error", "line": 3, "text": "Application type mismatch: The argument\n  h0\nhas type\n  …\nin the application\n  Finset.prod_le_one h0"},
                    {"severity": "error", "line": 5, "text": "Function expected at\n  h\nbut …"}]}
            self.assertEqual(req, {"op": "names", "queries": ["Finset.prod_le_one₀", "Finset.prod_le_one'"], "limit": 5,
                                   "file": "source"})
            return {"ok": True, "results": [
                {"query": "Finset.prod_le_one₀", "candidates": [
                    {"name": "Finset.prod_le_one₀", "type": "(∀ i ∈ s, 0 ≤ f i) → …", "module": "M"},
                    {"name": "Finset.prod_le_prod", "type": "…", "module": "M"}]},
                {"query": "Finset.prod_le_one'", "candidates": [
                    {"name": "Finset.prod_le_one", "type": "…", "module": "M"}]}]}
        server = SimpleNamespace(request=AsyncMock(side_effect=request))
        with patch.object(main, "lean", server, create=True), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
            r = await main.check("source")
        hint = [{"name": "Finset.prod_le_one₀", "type": "(∀ i ∈ s, 0 ≤ f i) → …"}]
        self.assertEqual([m.get("did_you_mean") for m in r["messages"]], [hint, hint, None])

    async def test_check_suggests_camel_case_renames(self):
        async def request(req):
            if req["op"] == "check":
                return {"ok": True, "passed": False, "decls": [], "messages": [
                    {"severity": "error", "line": 3, "text": "Unknown identifier `tendsto_finset_sum`"}]}
            self.assertEqual(req["queries"], ["tendsto_finset_sum", "tendstoFinset_sum", "tendsto_finsetSum"])
            return {"ok": True, "results": [
                {"query": "tendsto_finset_sum", "candidates": [
                    {"name": "tendsto_finset_prod", "type": "…", "module": "M"}]},
                {"query": "tendstoFinset_sum", "candidates": []},
                {"query": "tendsto_finsetSum", "candidates": [
                    {"name": "tendsto_finsetSum", "type": "∑", "module": "M"}]}]}
        server = SimpleNamespace(request=AsyncMock(side_effect=request))
        with patch.object(main, "lean", server, create=True), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
            r = await main.check("source")
        self.assertEqual(r["messages"][0]["did_you_mean"],
                         [{"name": "tendsto_finsetSum", "type": "∑"}, {"name": "tendsto_finset_prod", "type": "…"}])

    async def test_check_keeps_deprecation_for_the_failed_application(self):
        msgs = [{"severity": "warning", "line": 7, "text": "`A.b` has been deprecated: Use `A.c` instead\n\nNote: …"},
                {"severity": "error", "line": 7, "text": "Function expected at\n  A.b\nbut …"},
                {"severity": "warning", "line": 9, "text": "`A.d` has been deprecated: Use `A.e` instead"},
                {"severity": "error", "line": 9, "text": "Tactic `rewrite` failed"}]
        server = SimpleNamespace(request=AsyncMock(side_effect=lambda req: {
            "ok": True, "passed": False, "decls": [], "messages": [dict(m) for m in msgs]}))
        with patch.object(main, "lean", server, create=True), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
            r = await main.check("source", suggest=False)
        self.assertEqual(r["messages"], [
            {**msgs[1], "deprecated": "`A.b` has been deprecated: Use `A.c` instead"}, msgs[3]])
        self.assertEqual(r["style_warnings"], 2)

    async def test_mismatch_in_instances_only_is_explained(self):
        msgs = [{"severity": "error", "line": 5, "text": "Type mismatch\n  h\nhas type\n  (@Finset.filter ℕ p inst✝ s).card = 1\n"
                 "but is expected to have type\n  (@Finset.filter ℕ p (fun x => Classical.propDecidable (p x)) s).card = 1"},
                {"severity": "error", "line": 9, "text": "Tactic `rewrite` failed: Did not find an occurrence of the pattern\n"
                 "  (Finset.filter p s).card\nin the target expression\n  (Finset.filter p s).card = 1\n\ns : Finset ℕ\n⊢ x"},
                {"severity": "error", "line": 12, "text": "Tactic `rewrite` failed: Did not find an occurrence of the pattern\n"
                 "  a + b\nin the target expression\n  b + a = 1\n\n⊢ b + a = 1"}]
        server = SimpleNamespace(request=AsyncMock(side_effect=lambda req: {
            "ok": True, "passed": False, "decls": [], "messages": [dict(m) for m in msgs]}))
        with patch.object(main, "lean", server, create=True):
            r = await main.check("source", suggest=False)
        a, b, c = r["messages"]
        self.assertEqual(a["differs"], ["inst✝", "(fun x => Classical.propDecidable (p x))"])
        self.assertIn("instance", a["note_hidden_args"])
        self.assertIn("pp.explicit", b["note_hidden_args"])
        self.assertNotIn("note_hidden_args", c)

    async def test_results_with_a_linked_proof_say_so(self):
        link = {"kind": "lean4", "link": "https://example.org/P.lean"}
        server = SimpleNamespace(request=AsyncMock(return_value={"ok": True, "results": [
            {"name": "Erdos16.erdos_16.variant.erdos", "status": "unproven"}, {"name": "Other.x"}]}))
        with patch.object(main, "lean", server, create=True), \
                patch.dict(main.external_proofs, {"Erdos16.erdos_16.variant.erdos": [link]}, clear=True):
            r = await main.search(source="erdos:16")
        self.assertEqual(r["results"][0]["external_proof"], [link])
        self.assertNotIn("external_proof", r["results"][1])

    async def test_formal_conjectures_statements_carry_their_category(self):
        server = SimpleNamespace(request=AsyncMock(return_value={"ok": True, "results": [
            {"name": "Erdos59.erdos_59.variants.c4", "status": "unproven"}, {"name": "Other.x"}]}))
        with tempfile.TemporaryDirectory() as d:
            proofs = os.path.join(d, "fc-formal-proofs.ndjson")
            open(proofs, "w").close()
            with open(os.path.join(d, "fc-categories.ndjson"), "w") as f:
                f.write('{"category":"research open","n":"Erdos59.erdos_59.variants.c4"}\n')
            cats = main.load_categories([proofs])
        with patch.object(main, "lean", server, create=True), patch.dict(main.categories, cats, clear=True):
            r = await main.search(source="erdos:59")
        self.assertEqual(r["results"][0]["category"], "research open")
        self.assertNotIn("category", r["results"][1])

    async def test_source_search_keeps_the_problems_own_file_first_up_to_limit(self):
        rows = [{"name": "Other.a", "sources": ["erdos:241", "erdos:30"], "status": "unproven"},
                {"name": "E30.a", "sources": ["erdos:30"], "status": "unproven"},
                {"name": "Other.b", "sources": ["erdos:44", "erdos:30"], "status": "proved"},
                {"name": "E30.b", "sources": ["erdos:30"], "status": "proved"}]
        server = SimpleNamespace(request=AsyncMock(side_effect=lambda _: {"ok": True, "statements": list(rows)}))
        with patch.object(main, "lean", server, create=True):
            r = await main.search(source="erdos:30", limit=3)
            self.assertEqual([s["name"] for s in r["statements"]], ["E30.a", "E30.b", "Other.a"])
            self.assertEqual(r["total"], 4)
            r = await main.search(source="erdos:30", proved_only=True)
            self.assertEqual([s["name"] for s in r["statements"]], ["E30.b", "Other.b"])
            self.assertEqual(r["total"], 2)

    async def test_erdos_source_order_applies_before_limit(self):
        module = "FormalConjectures.ErdosProblems.61"
        source = "erdos:61"
        rows = [{"name": f"Erdos61.erdos_61.variants.{name}", "sources": [source],
                 "module": module, "corpus": "formal-conjectures"} for name in ("a", "z")]
        server = SimpleNamespace(request=AsyncMock(return_value={"ok": True, "statements": rows}))
        with tempfile.TemporaryDirectory() as root:
            path = os.path.join(root, *module.split(".")) + ".lean"
            os.makedirs(os.path.dirname(path))
            with open(path, "w") as f:
                f.write("namespace Erdos61\nproblem erdos_61.variants.z : True := sorry\n"
                        "problem erdos_61.variants.a : True := sorry\nend Erdos61\n")
            with patch.object(main, "lean", server, create=True), \
                    patch.dict(main.source_roots, {"formal-conjectures": root}):
                r = await main.search(source=source, limit=1, detail=True)
        self.assertEqual(r["total"], 2)
        self.assertEqual(r["statements"][0]["name"], rows[1]["name"])
        self.assertIn("variants.z", r["statements"][0]["statement"])

    async def test_source_search_supports_offset_and_truncation_hint(self):
        # Erdős 91 Plan 1: `search(source="erdos:91")` truncated at limit=10 and rejected offset=10.
        rows = [{"name": f"E91.erdos_91.v{i}", "sources": ["erdos:91"], "status": "unproven"}
                for i in range(14)]
        server = SimpleNamespace(request=AsyncMock(side_effect=lambda _: {
            "ok": True, "statements": [dict(x) for x in rows]}))
        with patch.object(main, "lean", server, create=True), \
                patch.object(main, "attach_prior_art", side_effect=lambda r, s, d=True: r):
            p1 = await main.search(source="erdos:91")
            p2 = await main.search(source="erdos:91", offset=p1["next_offset"])
            bad = await main.search(name="foo", offset=1)
        self.assertTrue(p1["ok"])
        self.assertEqual(p1["total"], 14)
        self.assertEqual(len(p1["statements"]), 10)
        self.assertEqual(p1["next_offset"], 10)
        self.assertIn("offset=10", p1["hint"])
        self.assertIn("limit=14", p1["hint"])
        self.assertTrue(p2["ok"])
        self.assertEqual([s["name"] for s in p2["statements"]],
                         [f"E91.erdos_91.v{i}" for i in range(10, 14)])
        self.assertNotIn("next_offset", p2)
        self.assertNotIn("hint", p2)
        self.assertFalse(bad["ok"])
        self.assertIn("offset", bad["error"])

    async def test_module_listing_guesses_the_path_filters_and_drops_generated(self):
        def answer(req):
            if req["op"] == "decl_brief":
                self.assertTrue(req.get("values"))
                briefs = {
                    "Function.rightLim": {"name": "Function.rightLim", "type": "(ℝ → ℝ) → ℝ → ℝ",
                                          "value": "fun f x => limUnder (𝓝[>] x) f"},
                    "Monotone.le_rightLim": {"name": "Monotone.le_rightLim", "type": "Monotone f → f x ≤ rightLim f x"},
                }
                return {"ok": True, "decls": [briefs[n] for n in req["names"] if n in briefs]}
            m = req["module"]
            if m == "Mathlib.Order.LeftRightLim":
                return {"ok": False, "error": "no module", "modules_like": []}
            if m == "LeftRightLim":
                return {"ok": False, "error": "no module", "modules_like": [
                    "Mathlib.Topology.Order.LeftRightLim", "Mathlib.Topology.Order.LeftRightLimExtra"]}
            return {"ok": True, "kind": "module", "modules": {m: [
                "Monotone.leftLim_le", "Function.rightLim", "Function.rightLim.eq_def", "Monotone.le_rightLim"]}}
        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True):
            r = await main.search(module="Mathlib.Order.LeftRightLim", name="right lim")
            unfiltered = await main.search(module="Mathlib.Order.LeftRightLim")
        self.assertEqual(r["module"], "Mathlib.Topology.Order.LeftRightLim")
        self.assertIn("note_module", r)
        self.assertEqual(r["modules"], {"Mathlib.Topology.Order.LeftRightLim": [
            {"name": "Function.rightLim", "type": "(ℝ → ℝ) → ℝ → ℝ",
             "value": "fun f x => limUnder (𝓝[>] x) f"},
            {"name": "Monotone.le_rightLim", "type": "Monotone f → f x ≤ rightLim f x"}]})
        self.assertEqual(r["total"], 2)
        # Without `name` or `detail`, module listing stays names-only to keep large listings small.
        self.assertEqual(unfiltered["modules"], {"Mathlib.Topology.Order.LeftRightLim": [
            "Function.rightLim", "Monotone.le_rightLim", "Monotone.leftLim_le"]})
        self.assertIn("detail=True", unfiltered["hint"])

    async def test_module_listing_namespace_types_and_large_filter_cap(self):
        # Namespace listings resolve full names (`<ns>.<name>`) for `decl_brief`, and large
        # filtered listings (> MODULE_TYPE_LIMIT) stay compact unless `detail=True` is asked.
        many = [f"sidon_{i:02d}" for i in range(60)]
        seen_brief_names = []

        def answer(req):
            if req["op"] == "module_decls":
                if req["module"] == "StieltjesFunction":
                    return {"ok": True, "kind": "namespace", "modules": {"M.Stieltjes": ["measure", "measure_Ioc"]}}
                return {"ok": True, "kind": "module", "modules": {req["module"]: many}}
            seen_brief_names.append(req["names"])
            return {"ok": True, "decls": [{"name": n, "type": f"T({n})"} for n in req["names"]]}
        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True):
            ns = await main.search(module="StieltjesFunction", name="measure")
            big = await main.search(module="AquiferMemo.Big", name="sidon")
            big_detail = await main.search(module="AquiferMemo.Big", name="sidon", detail=True)
        self.assertEqual(seen_brief_names[0], ["StieltjesFunction.measure", "StieltjesFunction.measure_Ioc"])
        self.assertEqual(ns["modules"]["M.Stieltjes"], [
            {"name": "measure", "type": "T(StieltjesFunction.measure)"},
            {"name": "measure_Ioc", "type": "T(StieltjesFunction.measure_Ioc)"}])
        self.assertEqual(big["modules"]["AquiferMemo.Big"][0], "sidon_00")
        self.assertIn("note_types", big)
        self.assertEqual(big_detail["modules"]["AquiferMemo.Big"][0], {"name": "sidon_00", "type": "T(sidon_00)"})
        self.assertEqual(len(big_detail["modules"]["AquiferMemo.Big"]), 60)

    async def test_multi_token_empty_name_search_includes_and_hint(self):
        # Fix cycle 30 (Erdos 114 Work 1): empty multi-lemma search(name=...) or
        # search(module=..., name=...) explains AND matching and suggests parallel calls.
        def answer(req):
            if req["op"] == "names":
                if "Real.sin_sq Real.cos_sq" in req["queries"]:
                    return {"ok": True, "results": [
                        {"query": q, "candidates": [{"name": "Real.sin_sq_add_cos_sq", "type": "T"}]
                         if q == "Real.sin_sq Real.cos_sq" else []}
                        for q in req["queries"]]}
                return {"ok": True, "results": [{"query": q, "candidates": []} for q in req["queries"]]}
            if req["op"] == "decl_brief":
                return {"ok": True, "decls": []}
            return {"ok": True, "kind": "module", "modules": {
                "Mathlib.MeasureTheory.Measure.Hausdorff": ["MeasureTheory.Measure.nullSingletonClass_hausdorff"]}}

        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True):
            empty_multi = await main.search(name="lemma_a lemma_b")
            empty_single = await main.search(name="nonexistent_lemma")
            nonempty_multi = await main.search(name="Real.sin_sq Real.cos_sq")
            mod_empty_multi = await main.search(
                module="Mathlib.MeasureTheory.Measure.Hausdorff", name="lemma_a lemma_b")
        self.assertEqual(empty_multi["results"], [])
        self.assertIn("AND", empty_multi["hint"])
        self.assertIn("parallel", empty_multi["hint"])
        self.assertNotIn("hint", empty_single)
        self.assertNotIn("hint", nonempty_multi)
        self.assertEqual(mod_empty_multi["total"], 0)
        self.assertIn("AND", mod_empty_multi["hint"])
        self.assertIn("parallel", mod_empty_multi["hint"])

    def test_sorry_decls_keep_their_own_sorry_and_list_dependents_apart(self):
        sx = ["propext", "sorryAx"]
        r = {"decls": [{"name": "a1", "trust": "rejected", "axioms": sx, "line": 3},
                       {"name": "b1", "trust": "rejected", "axioms": sx, "line": 8},
                       {"name": "c1", "trust": "L1", "axioms": [], "line": 10}],
             "messages": [{"severity": "warning", "line": 3, "text": "declaration uses `sorry`"}]}
        main.compact_decls(r)
        main.compact_messages(r)
        self.assertEqual(r["sorry_decls"], ["a1"])
        self.assertEqual(r["sorry_dependents"], ["b1"])
        self.assertEqual(r["sorry_lines"], [3])

    async def test_source_search_lists_each_axiom_set_once(self):
        std, sorry = ["propext", "Classical.choice"], ["propext", "sorryAx"]
        rows = [{"name": "E.a", "sources": ["erdos:30"], "axioms": sorry},
                {"name": "E.b", "sources": ["erdos:30", "erdos:44"], "axioms": std},
                {"name": "E.c", "sources": ["erdos:30"], "axioms": sorry}]
        server = SimpleNamespace(request=AsyncMock(return_value={"ok": True, "statements": rows}))
        with patch.object(main, "lean", server, create=True):
            r = await main.search(source="erdos:30", detail=True)
        self.assertEqual(r["axiom_sets"], [sorry, std])
        self.assertEqual([s["axioms"] for s in r["statements"]], [0, 1, 0])
        self.assertEqual([s.get("other_sources") for s in r["statements"]], [None, ["erdos:44"], None])
        self.assertNotIn("sources", r["statements"][0])

    async def test_source_search_is_short_unless_detail_or_a_name_is_asked(self):
        # ADR 0031 decision 2: `search(source="erdos:89")` took 11 to 22 thousand characters
        std = ["propext", "Classical.choice"]
        rows = [{"name": "E89.erdos_89", "sources": ["erdos:89"], "axioms": std, "status": "unproven",
                 "trust": "rejected", "id": "v0:stmt:a", "module": "M", "corpus": "fc", "role": "problem",
                 "doc": "long " * 50, "statement": "theorem erdos_89 : True"},
                {"name": "E89.erdos_89.variants.grid", "sources": ["erdos:89", "erdos:90"], "axioms": std,
                 "status": "unproven", "doc": "grid", "statement": "theorem grid : True"}]
        server = SimpleNamespace(request=AsyncMock(side_effect=lambda _: {
            "ok": True, "statements": [dict(x) for x in rows]}))

        async def attach(r, source, detail=True):
            for s in r["statements"]:
                if s["name"] == "E89.erdos_89":
                    s["public_proofs"] = {"a/b": ["X.lean", "Y.lean"], "c/d": ["Z.lean"]}
                else:
                    s["public_proofs_by_authors"] = {"Grid": {"e/f": ["G.lean"]}}
                    s["upstream_formal_proof"] = [{"using": "lean4", "url": "u"}]
                    s["palomar"] = [{"url": "p", "theorem": "erdos_89.variants.grid"}]
            r["prior_art"] = {"repos": [{"repo": "a/b", "url": "https://github.com/a/b/blob/HEAD/E.lean"}
                                        | ({"local_imports": [{"module": "E.L"}]} if detail else {})],
                              "palomar": {"entries": [{"id": "P1", "title": "t"}, {"id": "P2"}], "searched": "s"},
                              "upstream": "main", "code_search": "gh", "note": "links only"}
            return r
        with patch.object(main, "lean", server, create=True), \
                patch.object(main, "attach_prior_art", side_effect=attach), \
                patch.object(main.prior_art, "work_proof", side_effect=lambda n: (
                    {"file": "dogfood/E89.lean", "sorry_free": False, "log": "l"} if n.endswith("grid") else None)):
            short = await main.search(source="erdos:89")
            full = await main.search(source="erdos:89", detail=True)
            named = await main.search(source="erdos:89", name="variants.grid")
            missing = await main.search(source="erdos:89", name="nope")
        self.assertEqual(short["statements"], [
            {"name": "E89.erdos_89", "status": "unproven", "trust": "rejected", "axioms": 0, "public_proofs": 2},
            {"name": "E89.erdos_89.variants.grid", "status": "unproven", "axioms": 0, "palomar": 1,
             "public_proofs_by_authors": 1, "upstream_formal_proof": True,
             "work_proof": "dogfood/E89.lean (sorry)"}])
        self.assertEqual(short["axiom_sets"], [std])  # axioms in every response (invariant 4)
        self.assertEqual(short["prior_art"], {"repos": ["a/b"], "palomar": 2})
        self.assertIn("detail=true", short["detail"])
        self.assertNotIn("definitions", short)
        self.assertIn("doc", full["statements"][0])
        self.assertEqual(full["prior_art"]["repos"][0]["local_imports"], [{"module": "E.L"}])
        self.assertEqual(full["statements"][1]["other_sources"], ["erdos:90"])
        self.assertEqual([s["name"] for s in named["statements"]], ["E89.erdos_89.variants.grid"])
        self.assertEqual(named["statements"][0]["statement"], "theorem grid : True")
        self.assertIn("local_imports", named["prior_art"]["repos"][0])
        self.assertFalse(missing["ok"])
        self.assertIn("E89.erdos_89", missing["names"])

    async def test_memo_source_lists_topics_and_entries(self):
        import tempfile
        long_type = "∀ (n : ℕ), " + " + ".join(f"x{i}" for i in range(80)) + " = 0"
        with tempfile.TemporaryDirectory() as root:
            os.mkdir(os.path.join(root, "AquiferMemo"))
            with open(os.path.join(root, "AquiferMemo", "Foo.lean"), "w") as f:
                f.write("/-\nMemo entries on foo.\n-/\nimport Mathlib\n\nnamespace AquiferMemo\n\n"
                        "/-- **Foo bound.** Every foo is small. Second sentence. -/\n"
                        "theorem foo_le (n : ℕ) : n ≤ n := le_rfl\n\n"
                        "private lemma hidden : True := trivial\n\n"
                        "def fooDef (n : ℕ) : ℕ := n + 1\n\n"
                        "lemma bar : True := trivial\n\nend AquiferMemo\n")
            briefs = {"AquiferMemo.foo_le": {"name": "AquiferMemo.foo_le", "type": long_type,
                                             "axioms": [], "status": "proved"},
                      "AquiferMemo.fooDef": {"name": "AquiferMemo.fooDef", "type": "ℕ → ℕ",
                                             "value": "fun n => n + 1"},
                      "AquiferMemo.bar": {"name": "AquiferMemo.bar", "type": "True",
                                          "axioms": [], "status": "proved"}}
            server = SimpleNamespace(request=AsyncMock(side_effect=lambda req: {
                "ok": True, "decls": [briefs[n] for n in req["names"] if n in briefs]}))
            with patch.object(main, "lean", server, create=True), \
                    patch.dict(main.source_roots, {"memo": root}):
                topics = await main.search(source="memo")
                self.assertEqual(topics["topics"], [{"topic": "Foo", "module": "AquiferMemo.Foo",
                                                     "count": 3, "about": "Memo entries on foo."}])
                r = await main.search(source="memo:Foo")
                self.assertEqual(r["module"], "AquiferMemo.Foo")
                # Entries carry types even when a docstring (`about`) is present, and `value` for defs.
                self.assertTrue(r["entries"][0]["type"].endswith("…"))
                self.assertEqual(r["entries"][0]["about"], "Foo bound. Every foo is small.")
                self.assertEqual(r["entries"][1]["value"], "fun n => n + 1")
                self.assertEqual(r["entries"][2], {"name": "AquiferMemo.bar", "kind": "theorem",
                                                   "line": 15, "type": "True", "status": "proved", "axioms": 0})
                self.assertIn("detail=True", r["hint"])
                self.assertEqual(r["axiom_sets"], [[]])
                # `detail=True` returns untruncated types.
                detailed = await main.search(source="memo:Foo", detail=True)
                self.assertEqual(detailed["entries"][0]["type"], long_type)
                # `name` filters inside the memo topic (and implies full types).
                filtered = await main.search(source="memo:Foo", name="foo")
                self.assertEqual([e["name"] for e in filtered["entries"]],
                                 ["AquiferMemo.foo_le", "AquiferMemo.fooDef"])
                self.assertEqual(filtered["entries"][0]["type"], long_type)
                self.assertEqual(filtered["total"], 2)
                self.assertEqual(filtered["total_in_topic"], 3)
                # Pagination includes `next_offset` and a clear `hint` with `limit`/`offset`/`name`.
                first = await main.search(source="memo:Foo", limit=1, proved_only=True)
                self.assertEqual(first["entries"], r["entries"][:1])
                self.assertEqual(first["next_offset"], 1)
                self.assertIn("limit=3", first["hint"])
                self.assertIn("offset=1", first["hint"])
                last = await main.search(source="memo:Foo", limit=2, offset=first["next_offset"],
                                         proved_only=True)
                self.assertEqual(last["entries"], r["entries"][1:])
                self.assertNotIn("next_offset", last)
                missing = await main.search(source="memo:Nope")
                self.assertFalse(missing["ok"])
                self.assertEqual(missing["topics"], ["Foo"])

    async def test_name_search_passes_values_and_detail_length(self):
        # Erdős 90 Finish 15, 329 Work 2-2: `search(name=…)` asks `aquifer-serve` for `def`/`abbrev`
        # bodies and returns them alongside types.
        seen = []

        async def request(req):
            seen.append(req)
            if req["op"] == "names":
                return {"ok": True, "results": [{"query": q, "candidates": [
                    {"name": "Erdos329.sqrtPartialDensity", "module": "FC.329", "type": "Set ℕ → ℕ → ℝ",
                     "kind": "def", "value": "fun A N => ↑(A ∩ Set.Icc 1 N).ncard / √↑N"}] if i == 0 else []}
                    for i, q in enumerate(req["queries"])]}
            return {"ok": True, "decls": []}
        server = SimpleNamespace(request=AsyncMock(side_effect=request))
        with patch.object(main, "lean", server, create=True):
            r = await main.search(name="sqrtPartialDensity")
            await main.search(name="sqrtPartialDensity", detail=True)
        self.assertTrue(seen[0].get("values"))
        self.assertNotIn("max_len", seen[0])
        self.assertEqual(r["results"][0]["kind"], "def")
        self.assertIn("ncard", r["results"][0]["value"])
        self.assertEqual(seen[2].get("max_len"), 1000)

    async def test_changed_server_code_asks_for_a_reconnect_without_the_reloader(self):
        server = SimpleNamespace(request=AsyncMock(return_value={"ok": True}))
        with patch.object(main, "lean", server, create=True):
            self.assertNotIn("server_stale", await main.resolve("True"))
            with patch.object(main.hot, "STARTED", ()):
                self.assertIn("reconnect", (await main.resolve("True"))["server_stale"])

    async def test_changed_server_code_is_loaded_without_a_reconnect(self):
        # a copy of the package under another name, so that reloading it leaves `main` alone
        with tempfile.TemporaryDirectory() as tmp:
            pkg = os.path.join(tmp, "aqhotcopy")
            shutil.copytree(os.path.dirname(main.__file__), pkg, ignore=shutil.ignore_patterns("__pycache__"))
            sys.path.insert(0, tmp)
            try:
                m = importlib.import_module("aqhotcopy.main")
                a = m.parse_args(["--project", tmp, "--serve-bin", os.path.join(tmp, "serve"),
                                  "--attempts", os.path.join(tmp, "attempts.sqlite")])
                m.setup(a)
                proxy = m.hot.install(m, a)
                lean, attempts = m.lean, m.attempts
                tick = [os.stat(os.path.join(pkg, "main.py")).st_mtime + 10]

                def edit(f, old, new):
                    path = os.path.join(pkg, f)
                    text = open(path).read()
                    self.assertIn(old, text)
                    open(path, "w").write(text.replace(old, new, 1))
                    tick[0] += 10
                    os.utime(path, (tick[0], tick[0]))

                async def call():
                    return await proxy.call_tool("attempt_list", {"stmt_id": "x"})

                self.assertEqual(await call(), {"ok": True, "attempts": []})
                edit("main.py", '{"ok": True, "attempts": attempts.list(stmt_id, limit)}',
                     '{"ok": True, "reloaded": True, "attempts": attempts.list(stmt_id, limit)}')
                r = await call()
                self.assertTrue(r["reloaded"])
                self.assertIsNot(proxy.module, m)
                # the Lean process and the attempts store are kept
                self.assertIs(proxy.module.lean, lean)
                self.assertIs(proxy.module.attempts, attempts)
                self.assertNotIn("server_stale", r)
                # a broken change keeps the previous code and says why
                edit("memo.py", '"""', 'syntax error here\n"""')
                r = await call()
                self.assertTrue(r["reloaded"])
                self.assertIn("SyntaxError", r["server_reload_error"])
                edit("memo.py", 'syntax error here\n', '')
                r = await call()
                self.assertNotIn("server_reload_error", r)
                self.assertNotIn("server_tools_changed", r)
                # a changed tool description is in use but the client has the old one
                edit("main.py", '"""Past attempts', '"""Earlier attempts')
                self.assertIn("server_tools_changed", await call())
            finally:
                sys.path.remove(tmp)
                for k in [k for k in sys.modules if k.startswith("aqhotcopy")]:
                    del sys.modules[k]

    async def test_verify_does_not_block_or_stop_resident_server(self):
        # dogfood/log/2026-12-17-erdos91-eight.md Finish #6: verify must not hold `lean.lock`
        # or stop the resident `aquifer-serve`, so `check` runs concurrently without waiting.
        started = asyncio.Event()
        release = asyncio.Event()
        server = SimpleNamespace(lock=asyncio.Lock(), stop=AsyncMock(),
                                 request=AsyncMock(return_value={"ok": True, "passed": True, "decls": [], "messages": []}),
                                 project="project", serve_bin="binary")

        async def audited(*args):
            server.stop.assert_not_awaited()
            self.assertFalse(server.lock.locked())
            self.assertEqual(args, ("project", "binary", "source", "Example.task"))
            started.set()
            await release.wait()
            return {"passed": True}

        with patch.object(main, "lean", server, create=True), patch.object(main, "verify_file", side_effect=audited):
            verify_task = asyncio.create_task(main.verify("source", "Example.task"))
            await started.wait()
            checked = await asyncio.wait_for(main.check("theorem ok : True := trivial", suggest=False), 1.0)
            self.assertTrue(checked["passed"])
            release.set()
            self.assertEqual(await verify_task, {"passed": True})
        server.stop.assert_not_awaited()
        self.assertFalse(server.lock.locked())

    async def test_verify_explains_compile_errors_like_check(self):
        server = SimpleNamespace(lock=asyncio.Lock(), stop=AsyncMock(), project="project", serve_bin="binary")
        failed = {"ok": True, "passed": False, "compiled": False, "phase": "compile", "messages": [
            {"severity": "error", "line": 2, "column": 2, "text":
             "Type mismatch\n  h\nhas type\n  (@Finset.filter ℕ p (fun x => Classical.propDecidable (p x)) s).card ≤ 3\n"
             "but is expected to have type\n  (@Finset.filter ℕ p inst✝ s).card ≤ 3"}]}
        with patch.object(main, "lean", server, create=True), \
                patch.object(main, "verify_file", AsyncMock(return_value=failed)):
            r = await main.verify("theorem task : True := by\n  exact h\n")
        self.assertIn("convert", r["messages"][0]["note_hidden_args"])
        self.assertIn("differs", r["messages"][0])

    async def test_check_compiles_a_served_module_with_its_own_imports(self):
        def clash(name):
            return {"severity": "error", "line": 1, "column": 0,
                    "text": f"'AquiferMemo.{name}' has already been declared",
                    "outside_imports": [{"name": f"AquiferMemo.{name}", "module": "AquiferMemo.Sidon"}]}

        for n, fresh in ((3, True), (1, False)):
            server = SimpleNamespace(
                request=AsyncMock(return_value={"ok": True, "passed": False,
                                                "messages": [clash(f"x{i}") for i in range(n)]}),
                lock=asyncio.Lock(), stop=AsyncMock(), project="project")
            compiled = AsyncMock(return_value={"ok": True, "passed": True, "messages": []})
            with patch.object(main, "lean", server, create=True), \
                    patch.object(main, "compile_messages", compiled), \
                    patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                r = await main.check("import Mathlib")
            if fresh:
                compiled.assert_awaited_once_with("project", "import Mathlib")
                server.stop.assert_awaited_once()
                self.assertTrue(r["passed"])
                self.assertEqual(r["environment"], "own_imports")
                self.assertIn("AquiferMemo.Sidon", r["note"])
            else:
                compiled.assert_not_awaited()
                self.assertFalse(r["passed"])

    async def test_check_and_verify_accept_an_absolute_path(self):
        import tempfile
        server = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value={"ok": True}),
                                 lock=asyncio.Lock(), stop=AsyncMock(), project="project", serve_bin="binary")
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "Work.lean")
            open(path, "w").write("import Mathlib\ntheorem x : True := trivial\n")
            with patch.object(main, "lean", server, create=True), \
                    patch.object(main, "verify_file", AsyncMock(return_value={"passed": True})) as vf, \
                    patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                await main.check(path)
                server.request.assert_awaited_with({"op": "check", "file": open(path).read(),
                                                    "suggest": False, "goal_text": False})
                await main.verify(path, "x")
                vf.assert_awaited_with("project", "binary", open(path).read(), "x")
                missing = await main.check(os.path.join(d, "Missing.lean"))
                self.assertFalse(missing["ok"])
                relative = await main.verify("MissingRelative.lean", "x")
                self.assertIn("repository root", relative["error"])
                # one-line sources that are not paths are passed through
                await main.check("theorem y : True := trivial")
                server.request.assert_awaited_with({"op": "check", "file": "theorem y : True := trivial",
                                                    "suggest": False, "goal_text": False})

    async def test_check_and_verify_resolve_relative_paths_from_repo_root(self):
        import tempfile
        server = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value={"ok": True}),
                                 lock=asyncio.Lock(), stop=AsyncMock(), project="project", serve_bin="binary")
        with tempfile.TemporaryDirectory() as root, tempfile.TemporaryDirectory() as outside:
            sub = os.path.join(root, "dogfood")
            os.makedirs(sub)
            target = os.path.join(sub, "Work.lean")
            src = "import Mathlib\ntheorem x : True := trivial\n"
            open(target, "w", encoding="utf-8").write(src)
            escaped = os.path.join(outside, "Secret.lean")
            open(escaped, "w", encoding="utf-8").write(src)
            link = os.path.join(sub, "Link.lean")
            os.symlink(escaped, link)
            with patch.object(main, "REPO_ROOT", root), \
                    patch.object(main, "lean", server, create=True), \
                    patch.object(main, "verify_file", AsyncMock(return_value={"passed": True})) as vf, \
                    patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                await main.check("dogfood/Work.lean")
                server.request.assert_awaited_with({"op": "check", "file": src,
                                                    "suggest": False, "goal_text": False})
                await main.verify("dogfood/Work.lean", "x")
                vf.assert_awaited_with("project", "binary", src, "x")
                missing = await main.check("dogfood/Missing.lean")
                self.assertFalse(missing["ok"])
                self.assertIn("repository root", missing["error"])
                self.assertIn("dogfood/Missing.lean", missing["error"])
                trav = await main.check("../outside.lean")
                self.assertFalse(trav["ok"])
                self.assertIn("escapes repository root", trav["error"])
                sym = await main.check("dogfood/Link.lean")
                self.assertFalse(sym["ok"])
                self.assertIn("escapes repository root", sym["error"])


if __name__ == "__main__":
    unittest.main()


class CamelJoinTests(unittest.TestCase):
    def test_not_mem_first(self):
        # dogfood/log/2026-12-03-erdos59-efr.md friction 14
        self.assertEqual(main.camel_joins("Finset.card_insert_of_not_mem")[0],
                         "Finset.card_insert_of_notMem")

    def test_finset_sum(self):
        self.assertIn("tendsto_finsetSum", main.camel_joins("tendsto_finset_sum"))


class ProvenanceTests(unittest.TestCase):
    def test_memo_results_carry_provenance_and_reload_on_change(self):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "memo-provenance.ndjson")
            with open(path, "w") as f:
                f.write('{"n": "AquiferMemo.a", "from": "Prove X", "date": "2026-12-02", "commit": "abc1234"}\n')
            prov = main.Provenance()
            prov.paths = [path]
            with patch.object(main, "provenance", prov):
                r = main.finish({"ok": True, "results": [{"name": "AquiferMemo.a"}, {"name": "Nat.succ"},
                                                         {"name": "AquiferMemo.a"}]})
                self.assertEqual(r["results"][0]["provenance"], 0)
                self.assertEqual(r["results"][2]["provenance"], 0)  # shared origins are listed once
                self.assertEqual(r["provenance_sets"],
                                 [{"from": "Prove X", "date": "2026-12-02", "commit": "abc1234"}])
                self.assertNotIn("provenance", r["results"][1])
                with open(path, "w") as f:
                    f.write('{"n": "AquiferMemo.a", "from": "Prove Y", "date": "2026-12-03", "commit": "def5678"}\n')
                os.utime(path, ns=(1, 1))
                r = main.finish({"ok": True, "results": [{"name": "AquiferMemo.a"}]})
                self.assertEqual(r["provenance_sets"][r["results"][0]["provenance"]]["from"], "Prove Y")


class ReloadTests(unittest.IsolatedAsyncioTestCase):
    async def test_changed_corpus_file_restarts_and_rebuilds(self):
        import tempfile
        from aquifer_mcp.lean import LeanServer
        from aquifer_mcp.nl import NLIndex
        with tempfile.TemporaryDirectory() as d:
            keys = os.path.join(d, "memo-keys.ndjson")
            open(keys, "w").write("a\n")
            lean = LeanServer(d, "serve", [], watch=[keys])
            lean.stop = AsyncMock()
            v1 = await lean.refresh()
            self.assertEqual(await lean.refresh(), v1)
            lean.stop.assert_not_called()
            idx = NLIndex()
            idx.version, idx.db = v1, object()
            os.utime(keys, ns=(1, 1))  # the memo was synced
            v2 = await lean.refresh()
            self.assertNotEqual(v1, v2)
            lean.stop.assert_awaited_once()
            self.assertNotEqual(idx.version, v2)  # the index is rebuilt at its next search


class RenameTests(unittest.IsolatedAsyncioTestCase):
    """Names Mathlib renamed and then deleted (dogfood/log/2026-12-03-erdos61-erha89.md friction 5,
    8, 10): the table from ingest/mathlib_renames.py leads to the current name."""

    def setUp(self):
        import json
        from aquifer_mcp.renames import Renames
        self.dir = tempfile.mkdtemp()
        rows = [{"old": "Finset.card_insert_of_not_mem", "new": ["Finset.card_insert_of_notMem",
                 "card_insert_of_notMem"], "since": "2025-05-23"},
                {"old": "le_or_lt", "new": ["le_or_gt"], "since": "2025-05-11"},
                {"old": "LE.le.le_or_lt", "new": ["LE.le.ge_or_lt"], "since": "2025-05-11"},
                {"old": "a_old", "new": ["a_mid"], "since": "1"},
                {"old": "a_mid", "new": ["a_new"], "since": "2"},
                {"old": "MeasureTheory.NoAtoms", "new": ["MeasureTheory.NullSingletonClass", "NullSingletonClass"],
                 "since": "2026-06-09"}]
        with open(os.path.join(self.dir, "mathlib-renames.ndjson"), "w") as f:
            f.writelines(json.dumps(r) + "\n" for r in rows)
        self.renames = Renames()
        self.renames.configure(self.dir)

    def tearDown(self):
        shutil.rmtree(self.dir)

    def test_bare_name_under_open_matches_by_suffix(self):
        self.assertEqual(self.renames.candidates("card_insert_of_not_mem")[0], "Finset.card_insert_of_notMem")

    def test_exact_old_name_wins_alone(self):
        self.assertEqual(self.renames.candidates("le_or_lt"), ["le_or_gt"])

    def test_follows_later_renames(self):
        self.assertEqual(self.renames.candidates("a_old"), ["a_mid", "a_new"])

    async def test_check_puts_the_current_name_first(self):
        async def request(req):
            if req["op"] == "check":
                return {"ok": True, "passed": False, "decls": [], "messages": [
                    {"severity": "error", "line": 5, "text": "Unknown identifier `card_insert_of_not_mem`"}]}
            return {"ok": True, "results": [{"query": q, "candidates": [
                {"name": q if q == "Finset.card_insert_of_notMem" else "List.insert_of_not_mem", "type": "T"}]}
                for q in req["queries"]]}
        server = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=request))
        with patch.object(main, "lean", server, create=True), patch.object(main, "renames", self.renames), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
            r = await main.check("source")
        first = r["messages"][0]["did_you_mean"][0]
        self.assertEqual(first["name"], "Finset.card_insert_of_notMem")
        self.assertEqual(first["renamed_from"], "Finset.card_insert_of_not_mem")

    def test_lookup_ignore_case(self):
        self.assertEqual(self.renames.lookup("noatoms"), [])
        hits = self.renames.lookup("noatoms", ignore_case=True)
        self.assertEqual(hits[0]["old"], "MeasureTheory.NoAtoms")
        self.assertEqual(hits[0]["new"][0], "MeasureTheory.NullSingletonClass")

    async def test_module_listing_follows_mathlib_renames(self):
        # Fix cycle 30 (Erdos 114 Work 2): search(module=..., name="NoAtoms") surfaces the
        # NullSingletonClass replacement and its declarations in that module.
        def answer(req):
            if req["op"] == "module_decls":
                if req["module"] == "Mathlib.MeasureTheory.Measure.Hausdorff":
                    return {"ok": True, "kind": "module", "modules": {
                        "Mathlib.MeasureTheory.Measure.Hausdorff": [
                            "MeasureTheory.Measure.hausdorffMeasure_real",
                            "MeasureTheory.Measure.nullSingletonClass_hausdorff",
                        ]}}
                return {"ok": True, "kind": "module", "modules": {req["module"]: ["Real.sin_sq"]}}
            return {"ok": True, "decls": [{
                "name": "MeasureTheory.Measure.nullSingletonClass_hausdorff",
                "type": "∀ X {d}, 0 < d → MeasureTheory.NullSingletonClass (hausdorffMeasure d)"}]}

        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True), patch.object(main, "renames", self.renames):
            hit = await main.search(module="Mathlib.MeasureTheory.Measure.Hausdorff", name="NoAtoms")
            combo = await main.search(module="Mathlib.MeasureTheory.Measure.Hausdorff", name="hausdorff noatoms")
            miss = await main.search(module="Mathlib.Analysis.Complex.Trigonometric", name="NoAtoms")
        self.assertEqual(hit["total"], 1)
        self.assertEqual(hit["modules"]["Mathlib.MeasureTheory.Measure.Hausdorff"][0]["name"],
                         "MeasureTheory.Measure.nullSingletonClass_hausdorff")
        self.assertIn("NullSingletonClass", hit["note_renamed"])
        self.assertEqual(combo["total"], 1)
        self.assertEqual(miss["total"], 0)
        self.assertIn("NullSingletonClass", miss["note_renamed"])


class FieldOnLemmaTests(unittest.IsolatedAsyncioTestCase):
    async def test_field_after_a_lemma_with_explicit_arguments_names_the_lemma(self):
        # Erdős 65 friction 28: `Walk.mem_support_append_iff.mp` is read as one unknown constant
        async def request(req):
            if req["op"] == "check":
                return {"ok": True, "passed": False, "decls": [], "messages": [{"severity": "error", "line": 6,
                        "text": "Unknown constant `SimpleGraph.Walk.mem_support_append_iff.mp`"}]}
            return {"ok": True, "results": [{"query": q, "candidates": (
                [{"name": "SimpleGraph.Walk.mem_support_append_iff", "type": "∀ (p) (p'), _ ↔ _"}]
                if q.endswith("mem_support_append_iff") else [{"name": "Iff.mp", "type": "T"}])}
                for q in req["queries"]]}
        server = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=request))
        with patch.object(main, "lean", server, create=True), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
            r = await main.check("source")
        first, second = r["messages"][0]["did_you_mean"]
        self.assertEqual(first["name"], "SimpleGraph.Walk.mem_support_append_iff")
        self.assertIn("(SimpleGraph.Walk.mem_support_append_iff _ _).mp", first["note"])
        self.assertEqual(second["name"], "Iff.mp")


class SourceContextTests(unittest.TestCase):
    """dogfood/log/2026-12-03-erdos61-erha89.md friction 1, 12: the docstring and the definitions a
    statement uses were read from the served file with grep."""

    TEXT = """/-
Copyright
-/
module

/-!
# Erdős Problem 61
theorem not_a_decl : True := trivial
-/

namespace Erdos61

/-
A lower bound.
-/
def IsLB (f : ℕ → ℝ) : Prop :=
  Base f

/-- base -/
def Base (f : ℕ → ℝ) : Prop := True

def Unused : Prop := True

/--
Erdős and Hajnal [ErHa89] proved it.
-/
@[category research solved, AMS 5]
theorem erdos_61.variants.erha89 :
    ∃ c > (0 : ℝ), IsLB (fun n => c) := by
  sorry

end Erdos61
"""

    def test_doc_statement_and_used_definitions(self):
        from aquifer_mcp import source_context
        rows = [{"name": "Erdos61.erdos_61.variants.erha89", "module": "M"}, {"name": "Other.x", "module": "N"}]
        defs = source_context.annotate(rows, {"M": self.TEXT})
        self.assertEqual(rows[0]["doc"], "Erdős and Hajnal [ErHa89] proved it.")
        self.assertEqual(rows[0]["statement"],
                         "theorem erdos_61.variants.erha89 : ∃ c > (0 : ℝ), IsLB (fun n => c)")
        self.assertNotIn("doc", rows[1])
        self.assertEqual([d["name"] for d in defs], ["IsLB", "Base"])
        self.assertEqual(defs[0]["doc"], "A lower bound.")
        self.assertTrue(defs[0]["source"].startswith("def IsLB"))
        self.assertNotIn("not_a_decl", [d["name"] for d in source_context.parse(self.TEXT)])


class RelatedRepeatTests(unittest.IsolatedAsyncioTestCase):
    """dogfood/log/2026-12-03-erdos53-upper.md friction 3, 2026-12-03-erdos61-erha89.md friction 6:
    the other sections' `sorry` goals got the same related results on every check."""

    async def test_a_sorry_goal_is_answered_once(self):
        goals = [{"at": "sorry", "line": 3, "goal": "⊢ A"}, {"at": "sorry", "line": 9, "goal": "⊢ B"}]
        server = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=lambda req: {
            "ok": True, "passed": False, "messages": [], "decls": [], "open_goals": [dict(g) for g in goals]}))
        nl = SimpleNamespace(search=AsyncMock(side_effect=lambda lean, q, n, proved_only: [
            {"name": "R" + q[-1], "type": "T"}]))
        with patch.object(main, "lean", server, create=True), patch.object(main, "nl_index", nl), \
                patch.dict(main.related_seen, {}, clear=True), \
                patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "on", "AQUIFER_NL_SEARCH": "on"}):
            first = await main.check("source")
            goals[1]["goal"] = "⊢ B'"  # the section being worked on changed
            second = await main.check("source")
        self.assertEqual([x["line"] for x in first["related_by_meaning"]], [3, 9])
        self.assertEqual([x["line"] for x in second["related_by_meaning"]], [9])
        self.assertEqual(second["related_repeated"], [3])


class PartialCheckTests(unittest.IsolatedAsyncioTestCase):
    SRC = ("import Mathlib\n\ndef f (n : ℕ) : ℕ := n + 1\n\n"
           "theorem a (n : ℕ) : f n = n + 1 := by\n  simp [f]\n\n"
           "/-- doc -/\n@[simp] lemma b : (fun x : ℕ => x) = id := by\n  funext x\n  rfl\n\n"
           "theorem c : f 0 = 1 := by\n  simp [f]\n\n"
           "theorem d : ∀ n : ℕ, n = n\n  | 0 => rfl\n  | n + 1 => by\n    have h := rfl\n    exact h\n")

    def test_other_theorems_take_sorry_and_lines_are_kept(self):
        from aquifer_mcp.partial import skip_proofs
        new, skipped, unknown = skip_proofs(self.SRC, ["c", "zz"])
        lines = new.split("\n")
        self.assertEqual(len(lines), len(self.SRC.split("\n")))
        self.assertEqual(lines[2], "def f (n : ℕ) : ℕ := n + 1")  # definitions are kept
        self.assertEqual(lines[4], "theorem a (n : ℕ) : f n = n + 1 := sorry")
        self.assertEqual(lines[8], "@[simp] lemma b : (fun x : ℕ => x) = id := sorry")
        self.assertEqual(lines[12:14], ["theorem c : f 0 = 1 := by", "  simp [f]"])
        self.assertIn("  | 0 => rfl", lines)  # no `:=` at depth 0: kept whole
        self.assertIn("    have h := rfl", lines)  # a `:=` inside an arm is not the proof
        self.assertEqual(skipped, {5: "a", 9: "b"})
        self.assertEqual(unknown, ["zz"])

    def test_let_in_a_statement_is_not_the_proof(self):
        # Erdős 81 Work 1: `let b : ℝ := …` in another theorem's statement was cut at its `:=`
        from aquifer_mcp.partial import proof_start, skip_proofs
        src = ("theorem arith (m : ℕ) :\n    let b : ℝ := m / 2\n    b ≤ m := by\n  intro b\n  sorry\n\n"
               "theorem z : True := by\n  trivial\n")
        new, skipped, _ = skip_proofs(src, ["z"])
        self.assertEqual(new.split("\n")[2], "    b ≤ m := sorry")
        self.assertEqual(skipped, {1: "arith"})
        self.assertEqual(proof_start("theorem t : True := by\n  let x := 1\n  trivial"), len("theorem t : True :="))
        self.assertEqual(proof_start("theorem t (outlet : ℕ) : True := trivial"), len("theorem t (outlet : ℕ) : True :="))

    async def test_check_only_drops_what_the_skipped_proofs_add(self):
        sent = {}

        def answer(req):
            sent.update(req)
            return {"ok": True, "passed": False, "decls": [
                {"name": "a", "line": 5, "trust": "rejected", "axioms": ["sorryAx"]},
                {"name": "c", "line": 13, "trust": "rejected", "axioms": ["sorryAx"]},
                {"name": "f", "line": 3, "trust": "L1", "axioms": []},
                {"name": "d", "line": 16, "trust": "L1", "axioms": []}],
                "messages": [{"severity": "warning", "line": 5, "text": "declaration uses `sorry`"},
                             {"severity": "warning", "line": 9, "text": "declaration uses `sorry`"}]}
        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True):
            r = await main.check(self.SRC, suggest=False, only=["c"])
        self.assertIn(":= sorry", sent["file"])
        self.assertTrue(r["passed"])  # no errors in what was elaborated
        self.assertEqual(r["skipped_proofs"], 2)
        self.assertEqual(r["decl_counts"], {"L1": 2, "sorry": 1})
        self.assertNotIn("sorry_lines", r)
        self.assertNotIn("sorry_dependents", r)
        self.assertNotIn("not_elaborated", r)
        self.assertIn("note_only", r)

    async def test_only_keeps_transitively_referenced_private_lemmas(self):
        # dogfood/log/2026-12-17-erdos91-eight.md §1-2 #2: `check(only=[pub])` must not sorry out
        # same-file `private` helpers transitively used by `only` targets.
        from aquifer_mcp.partial import skip_proofs_with_private
        src = (
            "import Mathlib\n\n"
            "private lemma priv_a : 1 = 1 := by\n  rfl\n\n"
            "private lemma priv_b : 1 = 1 := by\n  exact priv_a\n\n"
            "private lemma priv_via_def : 2 = 2 := by\n  rfl\n\n"
            "private def helper_def : 2 = 2 := priv_via_def\n\n"
            "private lemma priv_unused : 3 = 4 := by\n  omega\n\n"
            "theorem other_pub : 3 = 4 := by\n  exact priv_unused\n\n"
            "theorem pub : 1 = 1 := by\n"
            "  -- comment mentioning priv_unused must not pull it in\n"
            "  have _ := helper_def\n"
            "  exact priv_b\n"
        )
        new, skipped, unknown, inc = skip_proofs_with_private(src, ["pub"])
        self.assertEqual(unknown, [])
        self.assertEqual(inc, ["priv_a", "priv_b", "priv_via_def"])
        self.assertEqual(set(skipped.values()), {"priv_unused", "other_pub"})
        self.assertIn("exact priv_a", new)
        self.assertIn("exact priv_b", new)
        self.assertIn("private lemma priv_unused : 3 = 4 := sorry", new)
        self.assertIn("theorem other_pub : 3 = 4 := sorry", new)
        self.assertEqual(len(new.split("\n")), len(src.split("\n")))

        sent = {}

        def answer(req):
            sent.update(req)
            return {"ok": True, "passed": True, "decls": [], "messages": []}

        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True):
            r = await main.check(src, suggest=False, only=["pub"])
        self.assertEqual(r["included_private"], ["priv_a", "priv_b", "priv_via_def"])
        self.assertEqual(r["skipped_proofs"], 2)
        self.assertIn("exact priv_a", sent["file"])
        self.assertIn("private lemma priv_unused : 3 = 4 := sorry", sent["file"])

    async def test_rfl_proofs_are_preserved_in_only(self):
        from aquifer_mcp.partial import skip_proofs_with_private
        src = (
            "import Mathlib\n\n"
            "def mkPair (x y : Nat) : Nat × Nat := (x, y)\n\n"
            "@[simp] lemma mkPair_fst (x y : Nat) : (mkPair x y).1 = x := rfl -- inline comment\n\n"
            "@[simp] lemma mkPair_snd (x y : Nat) : (mkPair x y).2 = y := by rfl\n\n"
            "lemma mkPair_eta (x y : Nat) : mkPair x y = (x, y) := by\n  rfl\n\n"
            "lemma mkPair_refl (x : Nat) : x = x := Eq.refl x\n\n"
            "lemma fake_refl (x : Nat) : x = x := Eq.refl sorry\n\n"
            "lemma multi_step (x : Nat) : x + 0 = x := by\n  simp\n\n"
            "theorem target (x y : Nat) : (mkPair x y).1 = x := by\n  simp only [mkPair_fst]\n"
        )
        new, skipped, unknown, inc = skip_proofs_with_private(src, ["target"])
        self.assertEqual(unknown, [])
        self.assertEqual(inc, [])
        self.assertEqual(set(skipped.values()), {"fake_refl", "multi_step"})
        self.assertIn(":= rfl -- inline comment", new)
        self.assertIn(":= by rfl", new)
        self.assertIn("lemma mkPair_eta (x y : Nat) : mkPair x y = (x, y) := by\n  rfl", new)
        self.assertIn(":= Eq.refl x", new)
        self.assertIn("lemma fake_refl (x : Nat) : x = x := sorry", new)
        self.assertIn("lemma multi_step (x : Nat) : x + 0 = x := sorry", new)
        self.assertEqual(len(new.split("\n")), len(src.split("\n")))

        sent = {}
        def answer(req):
            sent.update(req)
            return {"ok": True, "passed": True, "decls": [], "messages": []}
        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True):
            r = await main.check(src, suggest=False, only=["target"])
        self.assertTrue(r["passed"])
        self.assertEqual(r["skipped_proofs"], 2)
        self.assertIn(":= rfl -- inline comment", sent["file"])

    async def test_clean_skipped_tracks_clean_vs_tainted_and_hoists_skipped_deps(self):
        from aquifer_mcp.partial import skip_proofs_detailed
        src = (
            "namespace NS\n"
            "theorem clean_pub : 1 = 1 := by\n  omega\n\n"
            "theorem dirty_multiline : 1 = 2 := by\n  have h : True := trivial\n  sorry\n\n"
            "theorem dirty_wrapper : 1 = 2 := by\n  exact dirty_multiline\n\n"
            "theorem admit_pub : 1 = 2 := by\n  admit\n\n"
            "axiom bad_ax : False\n"
            "theorem ax_pub : False := by\n  exact bad_ax\n\n"
            "theorem target : 1 = 1 := by\n  exact clean_pub\n"
            "end NS\n"
        )
        new, skipped, unknown, inc, clean = skip_proofs_detailed(src, ["target"])
        self.assertEqual(unknown, [])
        self.assertEqual(inc, [])
        self.assertEqual(clean, {2: "clean_pub"})
        self.assertEqual(set(skipped.values()),
                         {"clean_pub", "dirty_multiline", "dirty_wrapper", "admit_pub", "ax_pub"})
        self.assertIn("theorem dirty_multiline : 1 = 2 := sorry", new)

        sent = {}
        def answer(req):
            sent.update(req)
            return {
                "ok": True, "passed": True,
                "decls": [
                    {"name": "NS.clean_pub", "line": 3, "trust": "rejected", "axioms": ["sorryAx"]},
                    {"name": "NS.target", "line": 18, "trust": "L1", "axioms": [],
                     "skipped_deps": ["NS.clean_pub"]},
                ],
                "messages": [{"severity": "warning", "line": 3, "text": "declaration uses `sorry`"}],
            }
        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True):
            r = await main.check(src, suggest=False, only=["target"], imports=["Mathlib"])
        # Line 2 in `src` shifts to line 3 after prepending `import Mathlib`.
        self.assertEqual(sent["clean_skipped"], [{"line": 3, "name": "clean_pub"}])
        self.assertEqual(r["skipped_deps"], ["NS.clean_pub"])
        self.assertEqual(r["decl_counts"], {"L1": 1})
        self.assertNotIn("skipped_deps", r["decls"])

        # A macro/elab using `sorry` disables `clean_skipped` conservatively.
        macro_src = (
            "macro \"todo\" : tactic => `(tactic| sorry)\n"
            "theorem h : True := by todo\n"
            "theorem t : True := h\n"
        )
        _, _, _, _, macro_clean = skip_proofs_detailed(macro_src, ["t"])
        self.assertEqual(macro_clean, {})


class MissingImportsTests(unittest.IsolatedAsyncioTestCase):
    async def test_imports_are_sent_and_outside_uses_become_missing_imports(self):
        """dogfood/log/2026-12-06-erdos65-cycle-lengths.md friction 17, 50: a draft under
        `import Mathlib` checked against the memo file's imports names the modules to add."""
        sent = {}

        def answer(req):
            sent.update(req)
            return {"ok": True, "passed": True, "messages": [], "decls": [], "uses_outside_imports": [
                {"decl": "draft_ncard", "name": "Finset.set_ncard_biUnion_le",
                 "module": "Mathlib.Data.Set.Card.Arithmetic"},
                {"decl": "draft_e", "name": "Real.exp_one_lt_d9",
                 "module": "Mathlib.Analysis.Complex.ExponentialBounds"},
                {"decl": "other", "name": "Real.pi_gt_three", "module": "Mathlib.Analysis.Real.Pi.Bounds"}]}
        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        src = "import Mathlib\n\ntheorem draft_ncard : True := trivial\n\ntheorem draft_e : True := trivial\n"
        with patch.object(main, "lean", server, create=True):
            r = await main.check(src, suggest=False, only=["draft_ncard", "draft_e"],
                                 imports=["Mathlib.Tactic"])
        self.assertEqual(sent["reach_imports"], ["Mathlib.Tactic"])
        self.assertEqual(r["missing_imports"], [
            {"module": "Mathlib.Analysis.Complex.ExponentialBounds", "uses": ["Real.exp_one_lt_d9"]},
            {"module": "Mathlib.Data.Set.Card.Arithmetic", "uses": ["Finset.set_ncard_biUnion_le"]}])
        self.assertNotIn("uses_outside_imports", r)
        self.assertNotIn("note_outside", r)
        self.assertNotIn("missing_instances", r)

    async def test_missing_imports_reports_implicit_instances_and_included_private(self):
        """dogfood/log/2026-12-17-erdos91-eight.md Finish #5: implicit instances from excluded
        imports (directly or via `included_private` helpers) are surfaced in `missing_imports`
        and `missing_instances`."""
        def answer(req):
            return {"ok": True, "passed": True, "messages": [], "decls": [], "uses_outside_imports": [
                {"decl": "helper", "name": "fact_finrank_euclideanSpace_fin_two",
                 "module": "FormalConjecturesForMathlib.Geometry.«2d»",
                 "instance": True, "type": "Fact (Module.finrank ℝ Pt = 2)", "instead": []},
                {"decl": "pub_thm", "name": "fact_finrank_euclideanSpace_fin_two",
                 "module": "FormalConjecturesForMathlib.Geometry.«2d»",
                 "instance": True, "type": "Fact (Module.finrank ℝ Pt = 2)", "instead": []},
                {"decl": "pub_thm", "name": "SomeMod.altInst",
                 "module": "SomeMod", "instance": True, "type": "SomeClass α",
                 "instead": ["Mathlib.goodInst"]},
                {"decl": "unrelated", "name": "OtherMod.inst",
                 "module": "OtherMod", "instance": True, "type": "OtherClass α", "instead": []}]}
        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        src = ("import FormalConjectures.ErdosProblems.«91»\n\n"
               "private lemma helper : True := trivial\n\n"
               "theorem pub_thm : True := helper\n\n"
               "theorem unrelated : True := trivial\n")
        with patch.object(main, "lean", server, create=True):
            r = await main.check(src, suggest=False, only=["pub_thm"], imports=["Mathlib"])
        self.assertEqual(r["included_private"], ["helper"])
        self.assertEqual(r["missing_imports"], [
            {"module": "FormalConjecturesForMathlib.Geometry.«2d»",
             "uses": ["fact_finrank_euclideanSpace_fin_two"]},
            {"module": "SomeMod", "uses": ["SomeMod.altInst"]}])
        self.assertEqual(r["missing_instances"], [
            {"name": "SomeMod.altInst", "module": "SomeMod", "type": "SomeClass α",
             "instead": ["Mathlib.goodInst"], "used_by": ["pub_thm"]},
            {"name": "fact_finrank_euclideanSpace_fin_two",
             "module": "FormalConjecturesForMathlib.Geometry.«2d»",
             "type": "Fact (Module.finrank ℝ Pt = 2)",
             "used_by": ["helper", "pub_thm"]}])
        self.assertIn("note_missing_instances", r)
        self.assertNotIn("uses_outside_imports", r)

    async def test_missing_imports_and_instances_prioritize_non_mathlib_and_cap_size(self):
        """Fix Cycle 36: non-Mathlib/core modules and implicit instances are prioritized
        and preserved (e.g. FormalConjecturesForMathlib.*), while Mathlib/core instances
        and huge module/uses lists are capped so the response stays compact."""
        import json

        rows = []
        # 30 Mathlib/core modules, each with 8 uses and 2 implicit instances
        for i in range(30):
            mod = f"Mathlib.Mod{i:02d}" if i < 25 else f"Init.Mod{i:02d}"
            for j in range(8):
                rows.append({"decl": "thm", "name": f"c_{i}_{j}", "module": mod})
            rows.append({
                "decl": f"thm_{i}", "name": f"Mathlib.inst_{i}_a", "module": mod,
                "instance": True, "type": "X" * 220,
                "instead": ["a1", "a2", "a3", "a4"],
            })
            rows.append({
                "decl": "thm", "name": f"Mathlib.inst_{i}_b", "module": mod,
                "instance": True, "type": "SmallClass α",
            })
        # Non-Mathlib FormalConjecturesForMathlib instance used across 5 decls
        for d in ["thm_a", "thm_b", "thm_c", "thm_d", "thm_e"]:
            rows.append({
                "decl": d, "name": "fact_finrank_euclideanSpace_fin_two",
                "module": "FormalConjecturesForMathlib.Geometry.«2d»",
                "instance": True, "type": "Fact (Module.finrank ℝ Pt = 2)", "instead": [],
            })

        server = SimpleNamespace(request=AsyncMock(return_value={
            "ok": True, "passed": True, "messages": [], "decls": [], "uses_outside_imports": rows,
        }))
        src = "import Mathlib\n\ntheorem thm : True := trivial\n"
        with patch.object(main, "lean", server, create=True):
            r = await main.check(src, suggest=False, imports=["Mathlib.Tactic"])

        # Non-Mathlib module appears first in missing_imports; total modules & uses are capped.
        self.assertEqual(r["missing_imports"][0]["module"], "FormalConjecturesForMathlib.Geometry.«2d»")
        self.assertEqual(len(r["missing_imports"]), main._MAX_MISSING_IMPORTS)
        self.assertEqual(r["missing_imports_omitted"], 31 - main._MAX_MISSING_IMPORTS)
        std_entry = r["missing_imports"][1]
        self.assertEqual(len(std_entry["uses"]), main._MAX_MISSING_IMPORT_USES)
        self.assertIn("uses_more", std_entry)

        # Non-Mathlib FormalConjecturesForMathlib instance is preserved; standard instances omitted.
        self.assertEqual(len(r["missing_instances"]), 1)
        inst = r["missing_instances"][0]
        self.assertEqual(inst["name"], "fact_finrank_euclideanSpace_fin_two")
        self.assertEqual(inst["used_by"], ["thm_a", "thm_b", "thm_c"])
        self.assertEqual(inst["used_by_more"], 2)
        self.assertEqual(r["missing_instances_omitted"], 60)
        self.assertIn("60 standard/excess", r["note_missing_instances"])
        self.assertLess(len(json.dumps(r, ensure_ascii=False).encode("utf-8")), 6144)

    async def test_missing_instances_caps_standard_mathlib_only_payload(self):
        """When only Mathlib/core instances exist, cap count, `type`, `instead`, and `used_by`."""
        import json

        rows = []
        for i in range(40):
            mod = f"Mathlib.Group.M{i:02d}"
            for d in ["d1", "d2", "d3", "d4", "d5"]:
                rows.append({
                    "decl": d, "name": f"inst_{i:02d}", "module": mod,
                    "instance": True, "type": "T" * 240,
                    "instead": ["i1", "i2", "i3", "i4", "i5"],
                })
        server = SimpleNamespace(request=AsyncMock(return_value={
            "ok": True, "passed": True, "messages": [], "decls": [], "uses_outside_imports": rows,
        }))
        src = "import Mathlib\n\ntheorem d1 : True := trivial\n"
        with patch.object(main, "lean", server, create=True):
            r = await main.check(src, suggest=False, imports=["Mathlib.Tactic"])

        self.assertEqual(len(r["missing_instances"]), main._MAX_STD_INSTANCES)
        self.assertEqual(r["missing_instances_omitted"], 40 - main._MAX_STD_INSTANCES)
        first = r["missing_instances"][0]
        self.assertEqual(len(first["type"]), main._MAX_INSTANCE_TYPE_LEN)
        self.assertTrue(first["type"].endswith("..."))
        self.assertEqual(first["instead"], ["i1", "i2", "i3"])
        self.assertEqual(first["instead_more"], 2)
        self.assertEqual(first["used_by"], ["d1", "d2", "d3"])
        self.assertEqual(first["used_by_more"], 2)
        self.assertLess(len(json.dumps(r, ensure_ascii=False).encode("utf-8")), 6144)

    async def test_check_prepends_imports_when_snippet_has_none_and_shifts_lines(self):
        """Fix Cycle 29 (Erdős 111 memo-mover): a snippet without `import` lines gets
        `imports` prepended so Lean's `restrictToImports` keeps their instances/lemmas,
        while line numbers and `only` skipping stay aligned to the original source."""
        sent = {}

        def answer(req):
            sent.update(req)
            # Prepended 2 import lines -> original lines 2 and 4 appear at 4 and 6
            return {
                "ok": True,
                "passed": False,
                "messages": [
                    {"severity": "warning", "line": 4, "column": 0, "text": "declaration uses `sorry`"},
                    {"severity": "error", "line": 6, "column": 2, "text": "unsolved goals",
                     "tactic": {"line": 6, "column": 2}},
                ],
                "decls": [
                    {"name": "skipped_thm", "line": 4, "trust": "rejected", "axioms": ["sorryAx"]},
                    {"name": "target_thm", "line": 6, "trust": "rejected", "axioms": []},
                ],
                "open_goals": [
                    {"line": 4, "at": "sorry", "goal": "True"},
                    {"line": 6, "at": "tactic", "goal": "False"},
                ],
                "uses_outside_imports": [],
            }

        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        src = (
            "-- import FakeComment\n"
            "theorem skipped_thm : True := trivial\n\n"
            "theorem target_thm : False := by\n"
            "  trivial\n"
        )
        with patch.object(main, "lean", server, create=True):
            r = await main.check(src, suggest=False, only=["target_thm"],
                                 imports=["Mathlib", "AquiferMemo.SimpleGraph"])
        self.assertTrue(sent["file"].startswith("import Mathlib\nimport AquiferMemo.SimpleGraph\n-- import FakeComment\n"))
        self.assertEqual(sent["reach_imports"], ["Mathlib", "AquiferMemo.SimpleGraph"])
        self.assertEqual(r["skipped_proofs"], 1)
        self.assertEqual(len(r["messages"]), 1)
        self.assertEqual(r["messages"][0]["line"], 4)
        self.assertEqual(r["messages"][0]["tactic"]["line"], 4)
        self.assertEqual(r["missing_imports"], [])

    def test_has_lean_imports(self):
        self.assertTrue(main._has_lean_imports("import Mathlib\n"))
        self.assertTrue(main._has_lean_imports("/- header -/\n-- note\nimport Mathlib\n"))
        self.assertTrue(main._has_lean_imports("prelude\nimport Init\n"))
        self.assertFalse(main._has_lean_imports("-- import Mathlib\nlemma a : True := trivial\n"))
        self.assertFalse(main._has_lean_imports("/-! doc -/\nlemma a : True := trivial\n"))
        self.assertFalse(main._has_lean_imports("open SimpleGraph in\nlemma a : True := trivial\n"))


class PartialGoalLineTests(unittest.TestCase):
    def test_goal_at_the_sorry_of_a_multiline_statement_is_dropped(self):
        # Erdős 65 friction 20: suggestions for skipped proofs whose `sorry` is below the name
        from aquifer_mcp.partial import drop_skipped, skip_proofs
        src = "theorem a (n : ℕ)\n    (h : n = n) :\n    n = n := by\n  exact h\n\ntheorem b : 1 = 1 := by\n  sorry\n"
        sent, skipped, _ = skip_proofs(src, ["b"])
        r = {"open_goals": [{"line": 3, "at": "sorry"}, {"line": 7, "at": "sorry"}],
             "suggestions": [{"line": 3}, {"line": 7}]}
        drop_skipped(r, skipped, sent)
        self.assertEqual(r["open_goals"], [{"line": 7, "at": "sorry"}])
        self.assertEqual(r["suggestions"], [{"line": 7}])


class LeanProcessTests(unittest.IsolatedAsyncioTestCase):
    async def test_a_cancelled_request_does_not_shift_the_answers(self):
        from aquifer_mcp.lean import LeanServer
        with tempfile.TemporaryDirectory() as d:
            script = os.path.join(d, "echo.py")
            open(script, "w").write(
                "import json, sys, time\n"
                "for line in sys.stdin:\n"
                "    req = json.loads(line)\n"
                "    time.sleep(req.get('sleep', 0))\n"
                "    print(json.dumps({'ok': True, 'op': req['op']}), flush=True)\n")
            lean = LeanServer(d, "serve", [])
            lean.cmd = [sys.executable, script]
            try:
                with self.assertRaises(asyncio.TimeoutError):
                    await asyncio.wait_for(lean.request({"op": "slow", "sleep": 0.5}), 0.1)
                self.assertEqual(lean.owed, 1)
                self.assertEqual((await lean.request({"op": "fast"}))["op"], "fast")
                self.assertEqual(lean.owed, 0)
            finally:
                await lean.stop()

    async def test_timeout_restart_bounds_wait_and_recovers_cleanly(self):
        # dogfood/log/2026-12-17-erdos91-eight.md §5 #4: a timed-out request triggers one
        # background restart; queued callers wait boundedly and never kill an in-progress warm.
        from aquifer_mcp import lean as lean_mod
        with tempfile.TemporaryDirectory() as d:
            starts_file = os.path.join(d, "starts.txt")
            script = os.path.join(d, "echo.py")
            with open(script, "w", encoding="utf-8") as f:
                f.write(
                    "import json, os, sys, time\n"
                    f"with open({starts_file!r}, 'a') as sf: sf.write('1\\n')\n"
                    "first = True\n"
                    "for line in sys.stdin:\n"
                    "    req = json.loads(line)\n"
                    "    if first:\n"
                    "        first = False\n"
                    "        time.sleep(float(os.environ.get('FAKE_BOOT', '0')))\n"
                    "    time.sleep(req.get('sleep', 0))\n"
                    "    print(json.dumps({'ok': True, 'op': req['op']}), flush=True)\n"
                )
            lean = lean_mod.LeanServer(d, "serve", [])
            lean.cmd = [sys.executable, script]
            lean.autowarm = True
            try:
                with patch.object(lean_mod, "TIMEOUT", 0.15), \
                        patch.object(lean_mod, "WARM_TIMEOUT", 2.0), \
                        patch.object(lean_mod, "LOCK_TIMEOUT", 0.6), \
                        patch.object(lean_mod, "CALL_TIMEOUT", 1.0), \
                        patch.dict("os.environ", {"FAKE_BOOT": "0.25"}):
                    # Initial warm + fast call
                    self.assertEqual((await lean.request({"op": "ping"}))["op"], "ping")
                    # Timed-out request triggers background restart; next request waits and succeeds
                    timed = await lean.request({"op": "slow", "sleep": 0.5})
                    self.assertFalse(timed["ok"])
                    self.assertTrue(timed.get("timed_out"))
                    recovered = await lean.request({"op": "after_timeout"})
                    self.assertTrue(recovered["ok"], recovered)
                    self.assertEqual(recovered["op"], "after_timeout")
                    # Exactly 2 process starts (initial + 1 background restart, no redundant restart)
                    with open(starts_file, encoding="utf-8") as sf:
                        self.assertEqual(len(sf.readlines()), 2)

                # When background warm exceeds LOCK_TIMEOUT, caller fails fast with retryable error
                # without killing `_warm()`, and a retry after warm finishes succeeds immediately.
                with patch.object(lean_mod, "TIMEOUT", 0.15), \
                        patch.object(lean_mod, "WARM_TIMEOUT", 2.0), \
                        patch.object(lean_mod, "LOCK_TIMEOUT", 0.12), \
                        patch.object(lean_mod, "CALL_TIMEOUT", 1.0), \
                        patch.dict("os.environ", {"FAKE_BOOT": "0.35"}):
                    timed2 = await lean.request({"op": "slow2", "sleep": 0.5})
                    self.assertTrue(timed2.get("timed_out"))
                    busy = await lean.request({"op": "too_early"})
                    self.assertFalse(busy["ok"])
                    self.assertTrue(busy.get("restarting"))
                    self.assertTrue(busy.get("retryable"))
                    # `_warm()` must still be running, not cancelled by caller's lock timeout
                    self.assertIsNotNone(lean.warming)
                    await asyncio.sleep(0.35)
                    ok = await lean.request({"op": "retry_ok"})
                    self.assertTrue(ok["ok"], ok)
                    self.assertEqual(ok["op"], "retry_ok")
                    with open(starts_file, encoding="utf-8") as sf:
                        self.assertEqual(len(sf.readlines()), 3)
            finally:
                if lean.warming and not lean.warming.done():
                    lean.warming.cancel()
                    try:
                        await lean.warming
                    except asyncio.CancelledError:
                        pass
                await lean.stop()

    async def test_timeout_restart_fails_fast_instead_of_blocking_for_lock_timeout(self):
        # 2026-12-18-erdos97-three-unit-distance.md friction 1: calling `check` while the server
        # is restarting after a timeout must return `restarting: True` in ~RESTART_WAIT (not wait
        # 90s LOCK_TIMEOUT or re-trigger a 60s timeout), while initial cold-start still waits up to
        # LOCK_TIMEOUT and succeeds.
        import time
        from aquifer_mcp import lean as lean_mod
        with tempfile.TemporaryDirectory() as d:
            script = os.path.join(d, "echo.py")
            with open(script, "w", encoding="utf-8") as f:
                f.write(
                    "import json, os, sys, time\n"
                    "first = True\n"
                    "for line in sys.stdin:\n"
                    "    req = json.loads(line)\n"
                    "    if first:\n"
                    "        first = False\n"
                    "        time.sleep(float(os.environ.get('FAKE_BOOT', '0')))\n"
                    "    time.sleep(req.get('sleep', 0))\n"
                    "    print(json.dumps({'ok': True, 'passed': True, 'op': req['op'], 'decls': [], 'messages': []}), flush=True)\n"
                )
            lean = lean_mod.LeanServer(d, "serve", [])
            lean.cmd = [sys.executable, script]
            lean.autowarm = True
            try:
                with patch.object(lean_mod, "TIMEOUT", 0.15), \
                        patch.object(lean_mod, "WARM_TIMEOUT", 2.0), \
                        patch.object(lean_mod, "LOCK_TIMEOUT", 1.5), \
                        patch.object(lean_mod, "RESTART_WAIT", 0.08), \
                        patch.object(lean_mod, "CALL_TIMEOUT", 2.0), \
                        patch.dict("os.environ", {"FAKE_BOOT": "0.45"}):
                    # Initial cold start (not after a timeout) still waits up to LOCK_TIMEOUT and succeeds
                    lean.warm()
                    first = await lean.request({"op": "ping"})
                    self.assertTrue(first["ok"], first)

                    # Trigger a request timeout -> background restart begins
                    timed = await lean.request({"op": "slow", "sleep": 0.4})
                    self.assertFalse(timed["ok"])
                    self.assertTrue(timed.get("timed_out"))

                    # Calling check during timeout restart fails fast in ~RESTART_WAIT (well under LOCK_TIMEOUT)
                    t0 = time.monotonic()
                    with patch.object(main, "lean", lean, create=True):
                        busy = await main.check("theorem t : True := trivial", suggest=False, only=["t"])
                    dt = time.monotonic() - t0
                    self.assertLess(dt, 0.35)
                    self.assertFalse(busy["ok"])
                    self.assertTrue(busy.get("restarting"))
                    self.assertTrue(busy.get("retryable"))
                    self.assertIn("elapsed_s", busy)
                    self.assertNotIn("skipped_proofs", busy)

                    # After background restart completes, check succeeds normally
                    await asyncio.sleep(0.5)
                    with patch.object(main, "lean", lean, create=True):
                        ok = await main.check("theorem t : True := trivial", suggest=False)
                    self.assertTrue(ok["ok"], ok)
                    self.assertTrue(ok["passed"], ok)
            finally:
                if lean.warming and not lean.warming.done():
                    lean.warming.cancel()
                    try:
                        await lean.warming
                    except asyncio.CancelledError:
                        pass
                await lean.stop()


class MessageNoteTests(unittest.IsolatedAsyncioTestCase):
    async def run_check(self, msgs, source="source", briefs=()):
        async def answer(req):
            if req["op"] == "decl_brief":
                return {"ok": True, "decls": [b for b in briefs if b["name"] in req["names"]]}
            return {"ok": True, "passed": False, "decls": [], "messages": [dict(m) for m in msgs]}
        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True):
            return await main.check(source, suggest=False)

    async def test_types_alike_up_to_bound_names_differ_in_hidden_arguments(self):
        r = await self.run_check([{"severity": "error", "line": 3, "text":
            "Type mismatch\n  h\nhas type\n  #({i ∈ s | p i}) ≤ 3\nbut is expected to have type\n  #({ψ ∈ s | p ψ}) ≤ 3"}])
        m = r["messages"][0]
        self.assertIn("bound variables", m["note_hidden_args"])
        self.assertNotIn("differs", m)

    async def test_omega_atoms_explain_the_failure(self):
        # Erdős 65 friction 14 (alike atoms), 61 (`?m`), 24・36・58 (a `set` name and its body)
        source = "theorem t : True := by\n  set r := T.root.val with hr\n  have := foo\n  omega\n"
        text = ("omega could not prove the goal:\na possible counterexample may satisfy the constraints\n"
                "  b ≥ 3\n  0 ≤ a ≤ 2\nwhere\n a := ↑{x ∈ s | x < 3}.card\n b := ↑{x ∈ s | x < 3}.card\n"
                " c := ↑(G.dist r v)\n d := ↑(G.dist T.root.val v)\n e := ↑(Walk.length ?m.12)")
        r = await self.run_check([{"severity": "error", "line": 4, "text": text}], source)
        notes = r["messages"][0]["note_omega"]
        self.assertIn("atoms a and b print alike", notes[0])
        self.assertIn("atom e contains a metavariable", notes[1])
        self.assertIn("`r` (set/let at line 2)", notes[2])
        self.assertEqual(len(notes), 4)

    async def test_omega_without_atoms_has_no_note(self):
        r = await self.run_check([{"severity": "error", "line": 3, "text": "omega could not prove the goal:\n"
                                   "a possible counterexample may satisfy the constraints\n  a ≥ 2\nwhere\n a := ↑n"}])
        self.assertNotIn("note_omega", r["messages"][0])

    async def test_rewrite_pattern_that_is_only_text_is_not_noted_as_hidden(self):
        r = await self.run_check([
            {"severity": "error", "line": 3, "text": "Tactic `rewrite` failed: Did not find an occurrence of the "
             "pattern\n  c * B\nin the target expression\n  m * (2 * c * B) = 5\n\n⊢ False"},
            {"severity": "error", "line": 4, "text": "Tactic `rewrite` failed: Did not find an occurrence of the "
             "pattern\n  l\nin the target expression\n  8 ≤ lam\n\n⊢ False"}])
        a, b = r["messages"]
        self.assertNotIn("note_hidden_args", a)
        self.assertIn("not as a subterm", a["note_not_subterm"])
        self.assertNotIn("note_hidden_args", b)
        self.assertNotIn("note_not_subterm", b)

    async def test_rewrite_pattern_with_metavariables(self):
        # 82 friction 8 (`?f` where the target has `f`), AK friction 7 (`s` inferred from `fun C hC`)
        r = await self.run_check([
            {"severity": "error", "line": 3, "text": "Tactic `rewrite` failed: Did not find an occurrence of the "
             "pattern\n  wsum (mu n) fun ω => wsum (mu n) fun ω' => ?f fun i => if i ∈ pairsIn s then ω' i else ω i\n"
             "in the target expression\n  wsum (mu n) f = wsum (mu n) fun ω => wsum (mu n) fun ω' => f fun i => "
             "if i ∈ pairsIn s then ω' i else ω i\n\n⊢ False"},
            {"severity": "error", "line": 4, "text": "Tactic `rewrite` failed: Did not find an occurrence of the "
             "pattern\n  #({C ∈ ?m.49 | (fun C => C ∩ pre n L) C ∈ ↑U})\nin the target expression\n"
             "  #(withTrace k L U) = #U * (n - L).choose (k - a)\n\n⊢ False"}])
        a, b = r["messages"]
        self.assertIn("`?…`", a["note_hidden_args"])
        self.assertNotIn("note_hidden_args", b)
        self.assertEqual(b["same_head_in_target"], ["#(withTrace k L U)"])
        self.assertIn("(s := …)", b["note_implicit_inferred"])

    async def test_rewrite_with_a_function_left_to_rw(self):
        # 82 friction 4: `rw [L _]` with `L : ∀ h, … h (i + 1) …`
        r = await self.run_check([{"severity": "error", "line": 3, "text": "Tactic `rewrite` failed: Did not find "
            "an occurrence of the pattern\n  ∑ i ∈ range 3, ?m.43 (i + 1)\nin the target expression\n"
            "  ∑ i ∈ range 3, g (i + 1) * 2 = (g 1 + g 2 + g 3) * 2\n\n⊢ False"}])
        m = r["messages"][0]
        self.assertNotIn("note_hidden_args", m)
        self.assertIn("`?m.43`", m["note_higher_order"])

    async def test_rewrite_blocked_by_unreduced_pair_projection(self):
        # 89 2b-3: `Finset.sum_finset_product` left `(n, a).1` unreduced, so `rw [← mul_sum]`
        # failed and `note_higher_order` blamed `?f` instead of suggesting `dsimp only`.
        r = await self.run_check([
            {"severity": "error", "line": 3, "text": "Tactic `rewrite` failed: Did not find an occurrence of the "
             "pattern\n  ∑ i ∈ ?s, ?a * ?f i\nin the target expression\n"
             "  ∑ a ∈ t n, g (n, a).1 * h (n, a).2 = g n * ∑ a ∈ t n, h a\n\n⊢ False"},
            {"severity": "error", "line": 4, "text": "Tactic `rewrite` failed: Did not find an occurrence of the "
             "pattern\n  g n\nin the target expression\n  g (Prod.fst (n, a)) = 0\n\n⊢ False"},
            {"severity": "error", "line": 5, "text": "Tactic `rewrite` failed: Did not find an occurrence of the "
             "pattern\n  f ?x * g ?x\nin the target expression\n  f (n, a).1 * g n = 0\n\n⊢ False"},
            {"severity": "error", "line": 6, "text": "Tactic `rewrite` failed: Did not find an occurrence of the "
             "pattern\n  ∑ i ∈ range 3, ?m.43 (i + 1)\nin the target expression\n"
             "  ∑ i ∈ range 3, g (i + 1) * 2 + (a, b).1 = 0\n\n⊢ False"}])
        sum_m, direct_m, dup_m, ho_m = r["messages"]
        self.assertNotIn("note_higher_order", sum_m)
        self.assertIn("dsimp only", sum_m["note_unreduced_proj"])
        self.assertIn("(n, a).1 → n", sum_m["unreduced_projections"])
        self.assertIn("dsimp only", direct_m["note_unreduced_proj"])
        self.assertIn("Prod.fst (n, a) → n", direct_m["unreduced_projections"])
        self.assertNotIn("note_hidden_args", dup_m)
        self.assertIn("dsimp only", dup_m["note_unreduced_proj"])
        # An unrelated pair projection must not suppress a genuine higher-order hole note.
        self.assertNotIn("note_unreduced_proj", ho_m)
        self.assertIn("`?m.43`", ho_m["note_higher_order"])

    async def test_timeout_of_a_long_declaration_is_cumulative(self):
        # 82 friction 15: light `nlinarith` lines timed out one after another
        source = "import Mathlib\ntheorem arith : True := by\n" + "  have : True := trivial\n" * 45 + "  trivial\n"
        t = "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached\nUse `set_option maxHeartbeats <num>` to set the limit."
        r = await self.run_check([{"severity": "error", "line": 2, "column": 0, "text": t},
                                  {"severity": "error", "line": 20, "column": 4, "text": t},
                                  {"severity": "error", "line": 30, "column": 4, "text": t}], source)
        for m in r["messages"]:
            self.assertNotIn("note_timeout_defeq", m)
            self.assertIn("lines 20, 30", m["note_timeout_cumulative"])
        short = "import Mathlib\ntheorem one : True := by\n  simp\n"
        r = await self.run_check([{"severity": "error", "line": 2, "column": 0, "text": t},
                                  {"severity": "error", "line": 3, "column": 2, "text": t}], short)
        self.assertIn("note_timeout_defeq", r["messages"][1])
        self.assertNotIn("note_timeout_cumulative", r["messages"][1])

    async def test_motive_explanation_stays_out_of_differs(self):
        r = await self.run_check([{"severity": "error", "line": 3, "text":
            "Type mismatch\n  h\nhas type\n  a_long_name_one + a_long_name_two = a_long_name_three\nbut is expected "
            "to have type\n  a_long_name_one + a_long_name_two = a_long_name_four\n\nThe motive is not type correct"}])
        self.assertEqual(r["messages"][0]["differs"], ["a_long_name_three", "a_long_name_four"])

    async def test_a_name_meaning_several_constants_under_open_is_noted(self):
        source = "import Mathlib\nopen Finset Filter\n  rw [mem_sdiff] at h\n  exact (mem_pi.mp h)\n  exact (mem_sdiff h)\n"
        briefs = [{"name": "Finset.mem_sdiff", "type": "a ∈ s \\ t ↔ a ∈ s ∧ a ∉ t"},
                  {"name": "Filter.mem_sdiff", "type": "s ∈ f \\ g ↔ …"},
                  {"name": "Finset.mem_pi", "type": "…"}, {"name": "Filter.mem_pi", "type": "…", "protected": True}]
        r = await self.run_check([{"severity": "error", "line": 3, "text": "Tactic `rewrite` failed"},
                                  {"severity": "error", "line": 4, "text": "type mismatch"},
                                  {"severity": "error", "line": 5, "text": "type mismatch",
                                   "local_use_columns": [9]}], source, briefs)
        a, b, c = r["messages"]
        self.assertEqual([x["name"] for x in a["ambiguous"][0]["means"]], ["Finset.mem_sdiff", "Filter.mem_sdiff"])
        self.assertNotIn("ambiguous", b)  # a protected name is not reached by `open`
        self.assertNotIn("ambiguous", c)
        self.assertNotIn("local_use_columns", c)

    async def test_goals_left_by_gcongr(self):
        # erdos82 friction 14 (a bullet for a goal gcongr closed), 16 (an "unused" branch still needed)
        g = {"line": 4, "goals_left": ["k / 4 ≤ h - 1"]}
        r = await self.run_check([
            {"severity": "error", "line": 5, "text": "No goals to be solved", "after_gcongr": {"line": 4, "goals_left": []}},
            {"severity": "warning", "line": 6, "text": "this tactic is never executed\n\nNote: This linter can be disabled with `set_option linter.unusedTactic false`", "after_gcongr": g},
            {"severity": "error", "line": 7, "text": "unknown identifier `x`", "after_gcongr": g}])
        a, b = r["messages"]
        self.assertIn("left 0 goal(s)", a["note_gcongr"])
        self.assertNotIn("after_gcongr", b)
        self.assertNotIn("note_gcongr", b)
        self.assertIn("left 1 goal(s): `k / 4 ≤ h - 1`", r["style"][0])

    async def test_ambiguous_name_shows_renamed_variants(self):
        # erdos82 friction 10: the nonnegative real version had become `Finset.prod_le_prod₀`
        source = "import Mathlib\nopen Finset Filter\n  prod_le_prod h0 h1\n"
        briefs = [{"name": "Finset.prod_le_prod", "type": "(∀ i ∈ s, f i ≤ g i) → …"},
                  {"name": "Filter.prod_le_prod", "type": "f₁ ×ˢ g₁ ≤ f₂ ×ˢ g₂ ↔ …"},
                  {"name": "Finset.prod_le_prod₀", "type": "(∀ i ∈ s, 0 ≤ f i) → …"},
                  {"name": "Finset.prod_le_prod'", "type": "…", "deprecated": {"use": "Finset.prod_le_prod"}}]
        r = await self.run_check([{"severity": "error", "line": 3, "text": "overloaded, errors"}], source, briefs)
        m = r["messages"][0]
        self.assertEqual([v["name"] for v in m["ambiguous"][0]["variants"]], ["Finset.prod_le_prod₀"])
        self.assertIn("`…₀`", m["note_variants"])

    async def test_protected_name_under_open_is_suggested(self):
        # erdos89 Work 1 friction 3, 2a friction 1: `open ArithmeticFunction`, `rw [mul_apply]`
        source = "import Mathlib\nopen Finset ArithmeticFunction\n  rw [mul_apply]\n"
        briefs = [{"name": "mul_apply", "type": "[self : IsMulApply F] (f g : F) (x : α), (f * g) x = f x * g x"},
                  {"name": "ArithmeticFunction.mul_apply", "type": "(f * g) n = ∑ x ∈ n.divisorsAntidiagonal, …",
                   "protected": True}]
        r = await self.run_check([{"severity": "error", "line": 3, "text":
                                   "failed to synthesize instance of type class\n  IsMulApply (ArithmeticFunction ℤ)"}],
                                 source, briefs)
        m = r["messages"][0]
        self.assertNotIn("ambiguous", m)
        h = m["protected_in_open"][0]
        self.assertEqual((h["name"], h["means"]["name"]), ("mul_apply", "mul_apply"))
        self.assertEqual([c["name"] for c in h["protected"]], ["ArithmeticFunction.mul_apply"])
        self.assertIn("`ArithmeticFunction.mul_apply` is protected", m["note_protected"])

    async def run_check_decls(self, decls, source, msgs=()):
        async def answer(req):
            return {"ok": True, "passed": False, "decls": [dict(d) for d in decls],
                    "messages": [dict(m) for m in msgs]}
        server = SimpleNamespace(request=AsyncMock(side_effect=answer))
        with patch.object(main, "lean", server, create=True):
            return await main.check(source, suggest=False)

    async def test_auto_bound_scoped_notation_is_warned(self):
        # erdos89 Work 1 friction 1: `ζ` without `open scoped ArithmeticFunction.zeta`
        source = ("import Mathlib\nopen Finset ArithmeticFunction\n"
                  "lemma zeta_mul_chi_nonneg (n : ℕ) : 0 ≤ ((ζ : ArithmeticFunction ℤ) * chi) n := by\n  sorry\n")
        decl = {"name": "zeta_mul_chi_nonneg", "kind": "theorem", "trust": "rejected", "axioms": ["sorryAx"],
                "line": 3, "notation_binders": [{"name": "ζ", "namespaces": ["ArithmeticFunction.zeta"]}]}
        r = await self.run_check_decls([decl], source)
        m = r["messages"][0]
        self.assertEqual(m["auto_bound_notation"]["name"], "ζ")
        self.assertIn("auto-bound", m["text"])
        self.assertIn("`open scoped ArithmeticFunction.zeta`", m["note_auto_bound"])
        # a variable the statement binds itself is intended
        bound = source.replace("(n : ℕ) :", "(n : ℕ) (ζ : ArithmeticFunction ℤ) :")
        r = await self.run_check_decls([decl], bound)
        self.assertFalse(any("auto_bound_notation" in m for m in r.get("messages") or []))
        bound = source.replace("0 ≤ ((ζ", "∀ ζ, 0 ≤ ((ζ")
        r = await self.run_check_decls([decl], bound)
        self.assertFalse(any("auto_bound_notation" in m for m in r.get("messages") or []))

    async def test_parse_error_in_scoped_notation_names_the_scope(self):
        # erdos89 Plan friction 2: `ℝ²` without `open scoped EuclideanGeometry`
        r = await self.run_check_decls([], "x", [{"severity": "error", "line": 1, "column": 61,
            "text": "unexpected token '²'; expected ')', ',' or ':'",
            "scoped_notation": [{"token": "ℝ²", "namespaces": ["EuclideanGeometry"]}]}])
        self.assertIn("`open scoped EuclideanGeometry`", r["messages"][0]["note_scoped_notation"])

    async def test_projection_on_a_function_names_its_explicit_arguments(self):
        # erdos89 Work 2b friction 1 (explicit `n` before an iff), 2a friction 2 (an implication)
        source = ("import Mathlib\n  obtain ⟨p, k, hp, hk, rfl⟩ := isPrimePow_nat_iff.1 hq\n"
                  "  exact Int.cast_nonneg.2 h\n  exact foo.mpr h\n")
        r = await self.run_check([
            {"severity": "error", "line": 2, "text": "Invalid projection: Projections cannot be used on functions, and\n"
             "  isPrimePow_nat_iff\nhas function type\n  ∀ (n : ℕ), IsPrimePow n ↔ ∃ p k, Nat.Prime p ∧ 0 < k ∧ p ^ k = n"},
            {"severity": "error", "line": 3, "text": "Invalid projection: Projections cannot be used on functions, and\n"
             "  Int.cast_nonneg\nhas function type `0 ≤ ?m.14 → 0 ≤ ↑?m.14`"},
            {"severity": "error", "line": 4, "text": "Invalid projection: Projections cannot be used on functions, and\n"
             "  foo\nhas function type\n  ∀ {α : Type} (a b : α) [inst : Foo α], a = b → (P a ↔ P b)"}], source)
        a, b, c = r["messages"]
        self.assertEqual(a["explicit_args"], ["(n : ℕ)"])
        self.assertIn("`(isPrimePow_nat_iff _).1`", a["note_projection"])
        self.assertIn("not an `↔`", b["note_projection"])
        self.assertIn("`Int.cast_nonneg _`", b["note_projection"])
        self.assertEqual(c["explicit_args"], ["(a : α)", "(b : α)", "(_ : a = b)"])
        self.assertIn("`(foo _ _ _).mpr`", c["note_projection"])

    async def test_ambiguity_error_keeps_only_listed_outside_constants(self):
        r = await self.run_check([{"severity": "error", "line": 3, "text":
            "Ambiguous term\n  mem_pi.mp h\nPossible interpretations:\n  Filter.mem_pi : …\n\n  Finset.mem_pi : …",
            "outside_imports": [{"name": "h", "module": "Compfiles.Usa1975P1"}]}])
        self.assertNotIn("outside_imports", r["messages"][0])

    # dogfood/log/2026-12-11-erdos79-minimal.md (fix cycle 16)
    async def test_subst_mismatch_is_not_explained_as_instances(self):
        source = "theorem t : True := by\n  have := 1\n  exact htop ▸ map_lt hH\n"
        r = await self.run_check([{"severity": "error", "line": 3, "text":
            "Type mismatch\n  map_lt hH\nhas type\n  @Subgraph.map (Fin (Fintype.card ↑K.verts)) G0 ψ H < M\n"
            "but is expected to have type\n  @Subgraph.map (Fin (Fintype.card ↑(map ψ ⊤).verts)) G0 ψ H < M"}], source)
        m = r["messages"][0]
        self.assertIn("lt_of_lt_of_eq", m["note_subst"])
        self.assertNotIn("note_hidden_args", m)
        self.assertIn("differs", m)

    async def test_small_notes_for_one_idiom_errors(self):
        source = "theorem t : True := by\n  simp only [coe_filter] at hS\n  simp\n"
        r = await self.run_check([
            {"severity": "error", "line": 1, "text": "failed to synthesize instance of type class\n"
             "  DecidablePred fun v => G.Adj v v\n\nHint: …"},
            {"severity": "error", "line": 1, "text": "Application type mismatch: The argument\n  fun m hm C => h C\n"
             "has type\n  ∀ m ∈ {n | P n}, ∀ (C : Foo m), Q C\nbut is expected to have type\n  {n | P n} ⊆ ?m.43\n"
             "in the application\n  csInf_le_csInf' hne fun m hm C => h C"},
            {"severity": "error", "line": 1, "text": "(deterministic) timeout at `isDefEq`, maximum number of "
             "heartbeats (200000) has been reached\nUse `set_option maxHeartbeats <num>` …"},
            {"severity": "error", "line": 2, "text": "`simp` made no progress", "goal": "S < 3",
             "hypotheses": [{"name": "x", "type": "ℕ"}, {"name": "hS", "type": "S ∈ {x ∈ s | x < 3}"}]},
            {"severity": "error", "line": 3, "text": "`simp` made no progress", "goal": "S < 3",
             "hypotheses": [{"name": "x", "type": "ℕ"}]}], source)
        dec, sub, timeout, at_h, target = r["messages"]
        self.assertIn("open scoped Classical in", dec["note_decidable"])
        self.assertIn("intro", sub["note_subset_binder"])
        self.assertIn("convert", timeout["note_timeout_defeq"])
        self.assertEqual(at_h["hypotheses"], [{"name": "hS", "type": "S ∈ {x ∈ s | x < 3}"}])
        self.assertNotIn("hypotheses", target)

    async def test_simp_no_progress_notes_missing_instances(self):
        # 90 friction 3: `simp only [Measure.addHaar_ball]` silently skipped `addHaar_ball` when
        # `[Nontrivial E]` was missing from the context.
        source = "theorem t : True := by\n  simp only [Measure.addHaar_ball, hr]\n"
        r = await self.run_check([
            {"severity": "error", "line": 2, "text": "`simp` made no progress",
             "goal": "μ (ball x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (ball 0 1)",
             "simp_missing_instances": [
                 {"lemma": "MeasureTheory.Measure.addHaar_ball", "missing_instances": ["Nontrivial E"]}]}],
            source)
        m = r["messages"][0]
        self.assertIn("MeasureTheory.Measure.addHaar_ball", m["note_simp_instances"])
        self.assertIn("Nontrivial E", m["note_simp_instances"])

    async def test_notes_for_quotient_and_obtain_hole(self):
        # Erdős 81 Work 2 friction 2 and Work 3 friction 1 (texts from the record and from Lean)
        source = ("theorem t : True := by\n  obtain ⟨c, hc⟩ := k ?_\n  · trivial\n  · exact hab\n"
                  "theorem u (h : 0 < x) (h0 : 0 ≤ x) : 0 < x + 1 := by\n  linarith\n")
        r = await self.run_check([
            {"severity": "error", "line": 4, "text": "No goals to be solved"},
            {"severity": "error", "line": 5, "text": "rcases tactic failed: x✝ : Quot.lift (fun l => a ∈ l) ⋯ "
             "(filter p s).val is not an inductive datatype"},
            {"severity": "warning", "line": 5, "text": "Variable name `h0` is not explicitly referenced.\n\nNote: This linter can be disabled with `set_option linter.unusedVariables false`"}],
            source)
        hole, quot = r["messages"]
        self.assertIn("line 2", hole["note_obtain_hole"])
        self.assertIn("mem_filter", quot["note_quot"])
        self.assertIn("linarith", r["style"][0])

    async def test_quot_from_a_finset_coerced_through_the_monad(self):
        # erdos82 friction 11: `U.filter (fun v => (v : ℕ) < k)` coerced `U : Finset (Fin n)`
        r = await self.run_check([{"severity": "error", "line": 4, "text":
            "Tactic `rcases` failed: `h1 : Quot.lift (fun l => y ∈ l) ⋯\n  (do\n      let a ← U\n      pure ↑a).val` "
            "is not an inductive datatype"}])
        note = r["messages"][0]["note_quot"]
        self.assertIn("fun v : Fin n", note)
        self.assertNotIn("mem_filter", note)

    async def test_timeout_notes_point_to_the_cause(self):
        timeout = ("(deterministic) timeout at `isDefEq`, maximum number of heartbeats (200000) has been "
                   "reached\nUse `set_option maxHeartbeats <num>` …")
        source = ("theorem t (s : Finset (ℕ × ℕ)) : True := by\n  calc a = ∑ p ∈ s, p.1 := rfl\n"
                  "    _ ≤ ∑ p, (p.1 + p.2) := le_rfl\n  trivial\n"
                  "theorem u : True := by\n  have := fun p => p.1\n  exact foo\n")
        r = await self.run_check([
            {"severity": "error", "line": 3, "column": 10, "tactic": {"line": 2, "column": 2}, "text": timeout},
            {"severity": "error", "line": 1, "column": 40, "text": timeout},
            {"severity": "error", "line": 6, "column": 2, "text": "Invalid projection: the type of `p` is not known"},
            {"severity": "error", "line": 7, "column": 2, "text": timeout}], source)
        calc, whole, proj, after = r["messages"]
        self.assertIn("`p` at line 3", calc["note_timeout_untyped"])
        self.assertNotIn("note_timeout_defeq", calc)
        self.assertIn("line 3", whole["note_earlier_error"])
        self.assertNotIn("note_timeout_defeq", whole)
        self.assertIn("line 6: Invalid projection", after["note_earlier_error"])
        self.assertNotIn("note_timeout_defeq", after)

    async def test_library_fixes_using_the_unproved_declaration_are_dropped(self):
        async def answer(req):
            return {"ok": True, "passed": False, "messages": [
                {"severity": "error", "line": 3, "text": "Unknown identifier `comap_compl`", "library_fixes": [
                    {"for": "expected", "replace": "comap_compl", "by": "_root_.Scratch.cc G f", "goals_left": 0},
                    {"for": "expected", "replace": "comap_compl", "by": "SimpleGraph.comap_compl f", "goals_left": 0}]}],
                "decls": [{"name": "Scratch.cc", "trust": "rejected", "axioms": ["sorryAx"]}]}
        with patch.object(main, "lean", SimpleNamespace(request=AsyncMock(side_effect=answer)), create=True):
            r = await main.check("source", suggest=False)
        self.assertEqual([f["by"] for f in r["messages"][0]["library_fixes"]], ["SimpleGraph.comap_compl f"])

    async def test_unknown_names_offer_own_declarations_and_imports(self):
        messages = [
            {"severity": "error", "text": "Invalid field `foo`: The environment does not contain `Function.foo`, so …"},
            {"severity": "error", "text": "Unknown identifier `comap_compl`"}]
        server = SimpleNamespace(request=AsyncMock(return_value={"results": [
            {"query": "Function.foo", "candidates": [{"name": "Function.mt", "type": "…", "module": "Init"}]},
            {"query": "comap_compl", "candidates": [
                {"name": "AquiferMemo.comap_compl_embedding", "type": "…", "module": "AquiferMemo.InducedFree",
                 "outside_imports": True}]}]}))
        with patch.object(main, "lean", server, create=True):
            await main.suggest_names({"messages": messages}, "import Mathlib\n", ["Scratch.IsAcyclic.foo", "Scratch.cc"])
        self.assertEqual(server.request.await_args.args[0]["file"], "import Mathlib\n")
        own = messages[0]["did_you_mean"][0]
        self.assertEqual(own["name"], "Scratch.IsAcyclic.foo")
        self.assertTrue(own["in_this_file"])
        self.assertIn("full name", own["note"])
        self.assertEqual(messages[1]["did_you_mean"][0]["import"], "AquiferMemo.InducedFree")
        self.assertIn("import", messages[1]["note_import"])

    async def test_a_structure_applied_as_a_function_gets_its_api(self):
        async def answer(req):
            if req["op"] == "module_decls":
                return {"ok": True, "kind": "namespace", "modules": {"Init.Core": ["irrefl", "mk", "rec"]}}
            if req["op"] == "decl_brief":
                return {"ok": True, "decls": [{"name": "Std.Irrefl.irrefl", "type": "∀ (a : α), ¬r a a"}]}
            return {"results": []}
        r = {"messages": [{"severity": "error", "text": "Function expected at\n  G.loopless\nbut this term has type\n"
                           "  Std.Irrefl G.Adj\n\nNote: Expected a function …"}]}
        with patch.object(main, "lean", SimpleNamespace(request=AsyncMock(side_effect=answer)), create=True):
            await main.explain_not_function(r)
        m = r["messages"][0]
        self.assertEqual(m["api"], [{"name": "Std.Irrefl.irrefl", "type": "∀ (a : α), ¬r a a"}])
        self.assertIn("Std.Irrefl", m["note_not_function"])

    async def test_get_not_found_offers_names_ending_alike(self):
        async def answer(req):
            if req["op"] == "names":
                return {"results": [{"query": q, "candidates": [
                    {"name": "Erdos79.IsRamseySizeLinear", "type": "…", "module": "M"},
                    {"name": "SimpleGraph.graphRamsey", "type": "…", "module": "FC"}]} for q in req["queries"]]}
            if req["op"] == "decl_brief":
                return {"ok": True, "decls": []}
            return {"ok": False, "error": "not found"}
        with patch.object(main, "lean", SimpleNamespace(request=AsyncMock(side_effect=answer)), create=True):
            r = await main.get("Erdos79.graphRamsey")
        self.assertEqual(r["did_you_mean"][0]["name"], "SimpleGraph.graphRamsey")


class UnclosedCommentTests(unittest.IsolatedAsyncioTestCase):
    """dogfood/log/2026-12-11-erdos82-upper.md 2: a path in the header comment opened a nested comment."""

    SRC = ("/- Erdős 82\nNext: /private/tmp/claude-501/-Users-admin/x.md\n-/\nimport Mathlib\n"
           "-- not /- here\ntheorem t : True := trivial\n")

    def test_scan(self):
        u = main.unclosed_comments(self.SRC)
        self.assertEqual(u["opened"]["line"], 1)
        self.assertEqual([p["line"] for p in u["nested"]][:1], [2])
        self.assertIsNone(main.unclosed_comments('/- a -/\nimport Mathlib\n-- /- b\ndef s := "/-"\n'))

    async def test_check_reports_it(self):
        err = {"ok": False, "error": "could not parse the file header: 7:0: unterminated comment"}
        with patch.object(main, "lean", SimpleNamespace(request=AsyncMock(return_value=err)), create=True):
            r = await main.check(self.SRC)
        self.assertEqual(r["unclosed_comments"]["nested"][0]["line"], 2)
        self.assertIn("note_unclosed_comment", r)


class UnservedMemoTests(unittest.IsolatedAsyncioTestCase):
    """dogfood/log/2026-12-16-erdos83-ak.md 11: a new memo topic imported before memo_sync.py."""

    async def test_check_names_memo_sync(self):
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "AquiferMemo"))
            open(os.path.join(d, "AquiferMemo", "NewTopic.lean"), "w").close()
            err = {"ok": False, "error": "imports outside the served environment: "
                                         "[AquiferMemo.NewTopic, AquiferMemo.Nowhere, Foo.Bar]"}
            with patch.object(main, "lean", SimpleNamespace(request=AsyncMock(return_value=err)), create=True), \
                    patch.dict(main.source_roots, {"memo": d}):
                r = await main.check("import AquiferMemo.NewTopic\n")
        self.assertEqual([m["module"] for m in r["unserved_memo"]], ["AquiferMemo.NewTopic"])
        self.assertIn("memo_sync.py", r["note_memo_sync"])
        self.assertIsNone(main.unserved_memo("imports outside the served environment: [Foo.Bar]"))


class FixCycle26Tests(unittest.IsolatedAsyncioTestCase):
    def test_instructions_and_tool_docs_match_schema_params(self):
        self.assertIn("get(id_or_name", main.INSTRUCTIONS)
        self.assertNotIn("get(name)", main.INSTRUCTIONS)
        self.assertIn("id_or_name", main.get.__doc__ or "")
        self.assertIn("bool", main.INSTRUCTIONS)
        self.assertIn("bool", main.search.__doc__ or "")
        self.assertIn("True", main.search.__doc__ or "")

    async def test_source_search_uses_served_docs_without_calling_lean(self):
        docs = [{
            "name": "Erdos91.erdos_91.variants.nine", "id": "v0:stmt:abc",
            "corpus": "formal-conjectures", "module": "FormalConjectures.ErdosProblems.«91»",
            "role": "problem", "status": "unproven", "trust": "rejected",
            "axioms": ["sorryAx"], "sources": ["erdos:91"],
        }]
        srv = SimpleNamespace(
            _stamp=lambda: ("v1",),
            is_busy=lambda: True,
            request=AsyncMock(side_effect=AssertionError("lean.request must not be called")),
        )
        async def passthrough(r, source, detail=True):
            return r
        with patch.object(main, "lean", srv, create=True), \
                patch.object(main.nl_index, "served_docs", docs), \
                patch.object(main.nl_index, "served_version", ("v1",)), \
                patch.object(main, "attach_prior_art", side_effect=passthrough):
            r = await main.search(source="erdos:91", name="nine")
        self.assertTrue(r["ok"], r)
        self.assertEqual([s["name"] for s in r["statements"]], ["Erdos91.erdos_91.variants.nine"])
        srv.request.assert_not_awaited()

    async def test_source_search_falls_back_to_corpus_files_while_restarting(self):
        with tempfile.TemporaryDirectory() as d:
            keys_path = os.path.join(d, "keys.ndjson")
            sources_path = os.path.join(d, "sources.ndjson")
            with open(keys_path, "w", encoding="utf-8") as f:
                f.write(json.dumps({
                    "n": ["Erdos91", "erdos_91", "variants", "nine"],
                    "mod": ["FormalConjectures", "ErdosProblems", "91"],
                    "h0": "h0:stmt:deadbeef",
                }) + "\n")
            with open(sources_path, "w", encoding="utf-8") as f:
                f.write(json.dumps({
                    "n": ["Erdos91", "erdos_91", "variants", "nine"],
                    "role": "problem",
                    "sources": [{"id": "erdos:91", "via": "name"}],
                }) + "\n")
            srv = SimpleNamespace(
                is_busy=lambda: True,
                request=AsyncMock(side_effect=AssertionError("lean.request must not be called")),
            )
            async def passthrough(r, source, detail=True):
                return r
            with patch.object(main, "lean", srv, create=True), \
                    patch.object(main.nl_index, "served_docs", None), \
                    patch.object(main, "corpus_specs", [("formal-conjectures", keys_path, sources_path, d)]), \
                    patch.object(main, "attach_prior_art", side_effect=passthrough):
                r = await main.search(source="erdos:91", name="nine")
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["statements"][0]["name"], "Erdos91.erdos_91.variants.nine")
        self.assertEqual(r["statements"][0]["id"], "v0:stmt:deadbeef")
        self.assertEqual(r["statements"][0]["module"], "FormalConjectures.ErdosProblems.«91»")
        srv.request.assert_not_awaited()

    async def test_memo_listing_skips_lean_while_restarting(self):
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "AquiferMemo"))
            with open(os.path.join(d, "AquiferMemo", "Plane.lean"), "w", encoding="utf-8") as f:
                f.write("import Mathlib\nnamespace AquiferMemo.Plane\n/-- Orientation. -/\ndef planeOrient : ℕ := 1\n")
            srv = SimpleNamespace(
                is_busy=lambda: True,
                request=AsyncMock(side_effect=AssertionError("lean.request must not be called")),
            )
            with patch.object(main, "lean", srv, create=True), \
                    patch.dict(main.source_roots, {"memo": d}), \
                    patch.object(main.nl_index, "served_docs", None):
                r = await main.search(source="memo:Plane")
        self.assertTrue(r["ok"], r)
        self.assertEqual([e["name"] for e in r["entries"]], ["AquiferMemo.Plane.planeOrient"])
        self.assertIn("restarting", r.get("note", ""))
        srv.request.assert_not_awaited()

    async def test_check_only_recognizes_def_and_abbrev_without_only_unknown(self):
        from aquifer_mcp.partial import skip_proofs_with_private
        src = (
            "import Mathlib\n\n"
            "private lemma priv_used_by_def : 1 = 1 := by\n  rfl\n\n"
            "private lemma priv_unused : 2 = 3 := by\n  omega\n\n"
            "def triCoords (i : Nat) : Nat := by\n  have _ := priv_used_by_def\n  exact i\n\n"
            "noncomputable abbrev myAbbr : Nat := 7\n\n"
            "theorem broken_other : 2 = 3 := by\n  exact priv_unused\n"
        )
        new, skipped, unknown, inc = skip_proofs_with_private(src, ["triCoords", "myAbbr"])
        self.assertEqual(unknown, [])
        self.assertEqual(inc, ["priv_used_by_def"])
        self.assertEqual(set(skipped.values()), {"priv_unused", "broken_other"})
        self.assertIn("exact i", new)
        self.assertIn("noncomputable abbrev myAbbr : Nat := 7", new)
        self.assertIn("theorem broken_other : 2 = 3 := sorry", new)

        sent = {}
        def answer(req):
            sent.update(req)
            return {"ok": True, "passed": True, "decls": [], "messages": []}
        with patch.object(main, "lean", SimpleNamespace(request=AsyncMock(side_effect=answer)), create=True):
            r = await main.check(src, suggest=False, only=["triCoords"])
        self.assertNotIn("only_unknown", r)
        self.assertIn("exact i", sent["file"])
        self.assertIn("theorem broken_other : 2 = 3 := sorry", sent["file"])

    def test_parse_lean_imports_and_served_module_for_path(self):
        from pathlib import Path
        src = (
            "/- block comment /- nested -/ -/\n"
            "-- line comment\n"
            "import Mathlib\n"
            "public import FormalConjecturesForMathlib.Geometry.«2d»\n"
            "import AquiferMemo.Counting\n\n"
            "namespace AquiferMemo\n"
            "theorem x : True := trivial\n"
        )
        self.assertEqual(
            main._parse_lean_imports(src),
            ["Mathlib", "FormalConjecturesForMathlib.Geometry.«2d»", "AquiferMemo.Counting"],
        )
        with tempfile.TemporaryDirectory() as d:
            proj = Path(d) / "served"
            memo_src = Path(d) / "Memo"
            proj.mkdir()
            memo_src.mkdir()
            os.symlink(memo_src, proj / "AquiferMemo")
            sidon = memo_src / "Sidon.lean"
            unsynced = memo_src / "NewTopic.lean"
            sidon.write_text("import Mathlib\n", encoding="utf-8")
            unsynced.write_text("import Mathlib\n", encoding="utf-8")
            (proj / "AquiferMemo.lean").write_text("import AquiferMemo.Sidon\n", encoding="utf-8")
            olean_dir = proj / ".lake" / "build" / "lib" / "lean" / "AquiferMemo"
            olean_dir.mkdir(parents=True)
            (olean_dir / "Sidon.olean").write_bytes(b"")
            srv = SimpleNamespace(project=str(proj), served_modules=["Mathlib", "AquiferMemo"])
            with patch.object(main, "lean", srv, create=True):
                self.assertEqual(main._served_module_for_path(sidon), "AquiferMemo.Sidon")
                self.assertIsNone(main._served_module_for_path(unsynced))

    async def test_lean_server_own_imports_reuses_worker_and_switches_cleanly(self):
        from aquifer_mcp.lean import LeanServer
        with tempfile.TemporaryDirectory() as d:
            starts = os.path.join(d, "starts.jsonl")
            script = os.path.join(d, "worker.py")
            with open(script, "w", encoding="utf-8") as f:
                f.write(
                    "import json, sys\n"
                    "mode = sys.argv[1]\n"
                    f"open({starts!r}, 'a', encoding='utf-8').write(mode + '\\n')\n"
                    "for line in sys.stdin:\n"
                    "    req = json.loads(line)\n"
                    "    print(json.dumps({'ok': True, 'mode': mode, 'op': req['op'], 'decls': [], 'messages': []}), flush=True)\n"
                )
            watch = os.path.join(d, "memo-keys.ndjson")
            open(watch, "w", encoding="utf-8").write("")
            lean = LeanServer(d, "serve", ["--modules", "Mathlib,AquiferMemo"], watch=[watch])
            lean.cmd = [sys.executable, script, "served"]
            lean.own_imports_cmd = lambda mods: [sys.executable, script, ",".join(mods)]
            try:
                r1 = await lean.request_own_imports(
                    {"op": "check"}, ["Mathlib", "AquiferMemo.Counting"], ("AquiferMemo.Sidon",)
                )
                self.assertEqual(r1["mode"], "AquiferMemo.Counting,Mathlib")
                # Repeat call and subset-imports call (e.g. Memo/Plane.lean) reuse the warm worker
                r2 = await lean.request_own_imports(
                    {"op": "check"}, ["Mathlib", "AquiferMemo.Counting"], ("AquiferMemo.Sidon",)
                )
                r3 = await lean.request_own_imports(
                    {"op": "check"}, ["Mathlib"], ("AquiferMemo.Plane",)
                )
                r_nl = await lean.request_mathlib({"op": "decl_brief", "names": ["Nat.add_comm"]})
                self.assertEqual((r2["mode"], r3["mode"], r_nl["mode"]), ("AquiferMemo.Counting,Mathlib",) * 3)
                # Checking the clashing module Counting itself restarts without Counting in _mode
                r4 = await lean.request_own_imports(
                    {"op": "check"}, ["Mathlib"], ("AquiferMemo.Counting",)
                )
                self.assertEqual(r4["mode"], "Mathlib")
                # Regular request switches back to full served mode
                r5 = await lean.request({"op": "get"})
                self.assertEqual(r5["mode"], "served")
                with open(starts, encoding="utf-8") as sf:
                    self.assertEqual([ln.strip() for ln in sf], [
                        "AquiferMemo.Counting,Mathlib", "Mathlib", "served"
                    ])
            finally:
                await lean.stop()

    async def test_check_preroutes_served_memo_file_to_own_imports(self):
        from aquifer_mcp.lean import LeanServer
        with tempfile.TemporaryDirectory() as d:
            proj = os.path.join(d, "served")
            memo_src = os.path.join(d, "Memo")
            os.makedirs(proj)
            os.makedirs(memo_src)
            os.symlink(memo_src, os.path.join(proj, "AquiferMemo"))
            sidon = os.path.join(memo_src, "Sidon.lean")
            open(sidon, "w", encoding="utf-8").write(
                "import Mathlib\n"
                "theorem a : True := trivial\n"
                "theorem b : True := trivial\n"
            )
            open(os.path.join(proj, "AquiferMemo.lean"), "w", encoding="utf-8").write(
                "import AquiferMemo.Sidon\n"
            )
            olean_dir = os.path.join(proj, ".lake", "build", "lib", "lean", "AquiferMemo")
            os.makedirs(olean_dir)
            open(os.path.join(olean_dir, "Sidon.olean"), "wb").write(b"")

            script = os.path.join(d, "worker.py")
            with open(script, "w", encoding="utf-8") as f:
                f.write(
                    "import json, sys\n"
                    "for line in sys.stdin:\n"
                    "    req = json.loads(line)\n"
                    "    if req['op'] == 'names':\n"
                    "        print(json.dumps({'ok': True, 'results': [{'query': 'Nat.typo', 'candidates': [{'name': 'Nat.add_comm', 'type': 'Prop'}]}]}), flush=True)\n"
                    "        continue\n"
                    "    src = req['file']\n"
                    "    msgs = []\n"
                    "    if ':= sorry' in src:\n"
                    "        msgs.append({'severity': 'warning', 'line': 2, 'column': 8, 'text': 'declaration uses `sorry`'})\n"
                    "    if 'Nat.typo' in src:\n"
                    "        msgs.append({'severity': 'error', 'line': 3, 'column': 20, 'text': 'Unknown constant `Nat.typo`'})\n"
                    "    passed = not any(m['severity'] == 'error' for m in msgs)\n"
                    "    print(json.dumps({'ok': True, 'passed': passed, 'messages': msgs, 'decls': []}), flush=True)\n"
                )
            lean = LeanServer(proj, "serve", ["--modules", "Mathlib,AquiferMemo"])
            lean.cmd = [sys.executable, "-c", "raise SystemExit('served process must not start')"]
            lean.own_imports_cmd = lambda mods: [sys.executable, script]
            try:
                with patch.object(main, "lean", lean, create=True), \
                        patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                    r = await main.check(sidon, only=["b"], suggest=False)
                    self.assertTrue(r["passed"], r)
                    self.assertEqual(r["environment"], "own_imports")
                    self.assertEqual(r["skipped_proofs"], 1)
                    self.assertEqual(r["messages"], [])

                    open(sidon, "w", encoding="utf-8").write(
                        "import Mathlib\n"
                        "theorem a : True := trivial\n"
                        "theorem b : True := Nat.typo\n"
                    )
                    bad = await main.check(sidon, only=["b"], suggest=False)
                    self.assertFalse(bad["passed"], bad)
                    self.assertEqual(bad["environment"], "own_imports")
                    self.assertEqual(bad["messages"][0]["did_you_mean"][0]["name"], "Nat.add_comm")
            finally:
                await lean.stop()


class MemoOverlayTests(unittest.IsolatedAsyncioTestCase):
    async def test_note_opens_warns_not_to_place_open_between_docstring_and_theorem(self):
        src = "\n".join([
            "import Mathlib",
            "open scoped Classical",
            "theorem moved_thm : True := trivial",
        ])
        server = SimpleNamespace(request=AsyncMock(return_value={"ok": True, "passed": True, "messages": [], "decls": []}))
        with patch.object(main, "lean", server, create=True):
            r = await main.check(src, suggest=False, only=["moved_thm"], imports=["Mathlib.Tactic"])
        self.assertIn("before any `/-- ... -/` docstring", r["note_opens"])

    async def test_check_overlays_unserved_new_memo_and_remaps_lines(self):
        from pathlib import Path
        with tempfile.TemporaryDirectory() as d:
            proj = Path(d) / "served"
            memo_src = Path(d) / "Memo"
            proj.mkdir()
            memo_src.mkdir()
            os.symlink(memo_src, proj / "AquiferMemo")
            (memo_src / "NewTopic.lean").write_text(
                "import Mathlib.Tactic\n"
                "namespace AquiferMemo\n"
                "open scoped BigOperators\n"
                "def helperVal (n : ℕ) : ℕ := n + 1\n"
                "theorem helper_thm : True := by\n"
                "  trivial\n"
                "end AquiferMemo\n",
                encoding="utf-8",
            )
            work = Path(d) / "Work.lean"
            work.write_text(
                "import Mathlib\n"
                "import AquiferMemo.NewTopic\n\n"
                "theorem skipped_thm : True := trivial\n\n"
                "theorem caller_thm : True := by\n"
                "  norm_num\n",
                encoding="utf-8",
            )
            captured = {}

            def answer(req):
                captured.update(req)
                lines = req["file"].split("\n")
                # Locate where caller_thm's `norm_num` ended up in the overlaid buffer
                norm_ln = next(i + 1 for i, l in enumerate(lines) if "norm_num" in l)
                skip_memo_ln = next(i + 1 for i, l in enumerate(lines) if "theorem helper_thm" in l)
                skip_work_ln = next(i + 1 for i, l in enumerate(lines) if "theorem skipped_thm" in l)
                return {
                    "ok": True,
                    "passed": False,
                    "messages": [
                        {"severity": "warning", "line": skip_memo_ln, "column": 8, "text": "declaration uses `sorry`"},
                        {"severity": "warning", "line": skip_work_ln, "column": 8, "text": "declaration uses `sorry`"},
                        {"severity": "error", "line": norm_ln, "column": 2, "text": "unsolved goals"},
                    ],
                    "decls": [
                        {"name": "AquiferMemo.helperVal", "kind": "def", "line": skip_memo_ln - 1, "trust": "L1", "axioms": []},
                        {"name": "AquiferMemo.helper_thm", "kind": "theorem", "line": skip_memo_ln, "trust": "rejected", "axioms": ["sorryAx"]},
                        {"name": "skipped_thm", "kind": "theorem", "line": skip_work_ln, "trust": "rejected", "axioms": ["sorryAx"]},
                        {"name": "caller_thm", "kind": "theorem", "line": norm_ln - 1, "trust": "rejected", "axioms": [], "skipped_deps": ["AquiferMemo.helper_thm"]},
                    ],
                }

            srv = SimpleNamespace(project=str(proj), served_modules=["Mathlib", "AquiferMemo"], request=AsyncMock(side_effect=answer))
            with patch.object(main, "lean", srv, create=True), \
                    patch.dict(main.source_roots, {"memo": str(proj)}), \
                    patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                r = await main.check(str(work), only=["caller_thm"], suggest=False)
            self.assertEqual(r["memo_overlay"], ["AquiferMemo.NewTopic"])
            self.assertIn("import Mathlib.Tactic", captured["file"])
            self.assertNotIn("import AquiferMemo.NewTopic", captured["file"])
            self.assertIn("section\n", captured["file"])
            self.assertTrue(any(e["name"] == "helper_thm" for e in captured["clean_skipped"]))
            self.assertEqual(r["skipped_proofs"], 1)
            self.assertEqual([m["line"] for m in r["messages"]], [7])
            self.assertEqual(r["decl_counts"], {"rejected": 1})
            self.assertNotIn("skipped_deps", r)

    async def test_check_overlays_modified_memo_and_transitive_dependents_in_own_imports(self):
        from pathlib import Path
        from aquifer_mcp.lean import LeanServer
        with tempfile.TemporaryDirectory() as d:
            proj = Path(d) / "served"
            memo_src = Path(d) / "Memo"
            proj.mkdir()
            memo_src.mkdir()
            os.symlink(memo_src, proj / "AquiferMemo")
            olean_dir = proj / ".lake" / "build" / "lib" / "lean" / "AquiferMemo"
            olean_dir.mkdir(parents=True)
            (proj / "AquiferMemo.lean").write_text("import AquiferMemo.Child\nimport AquiferMemo.Parent\n", encoding="utf-8")
            (olean_dir / "Child.olean").write_bytes(b"")
            (olean_dir / "Parent.olean").write_bytes(b"")
            (memo_src / "Child.lean").write_text(
                "import Mathlib\nnamespace AquiferMemo\ntheorem child_new : True := trivial\nend AquiferMemo\n",
                encoding="utf-8",
            )
            (memo_src / "Parent.lean").write_text(
                "import AquiferMemo.Child\nnamespace AquiferMemo\ntheorem parent_thm : True := child_new\nend AquiferMemo\n",
                encoding="utf-8",
            )
            # Ensure Child.lean is strictly newer than Child.olean while Parent.olean is newer than Parent.lean
            old_ns = (olean_dir / "Child.olean").stat().st_mtime_ns
            os.utime(memo_src / "Parent.lean", ns=(old_ns - 10_000_000, old_ns - 10_000_000))
            os.utime(memo_src / "Child.lean", ns=(old_ns + 50_000_000, old_ns + 50_000_000))

            work = Path(d) / "Work.lean"
            work.write_text(
                "import FormalConjectures.ErdosProblems.«864»\n"
                "import AquiferMemo.Parent\n\n"
                "theorem target_thm : True := AquiferMemo.parent_thm\n",
                encoding="utf-8",
            )

            seen_mods: list[tuple[str, ...]] = []
            seen_files: list[str] = []

            async def fake_own(req, imports, clash_modules=()):
                seen_mods.append(tuple(imports))
                seen_files.append(req["file"])
                lines = req["file"].split("\n")
                target_ln = next(i + 1 for i, l in enumerate(lines) if "theorem target_thm" in l)
                return {
                    "ok": True,
                    "passed": True,
                    "messages": [],
                    "decls": [{"name": "target_thm", "kind": "theorem", "line": target_ln, "trust": "L1", "axioms": []}],
                }

            srv = LeanServer(str(proj), "serve", ["--modules", "Mathlib,AquiferMemo"])
            srv.request = AsyncMock(side_effect=AssertionError("resident server must not run"))
            srv.request_own_imports = AsyncMock(side_effect=fake_own)
            self.assertEqual(
                srv.own_imports_cmd(("FormalConjectures.ErdosProblems.«864»", "Mathlib")),
                ["lake", "env", "serve", "--modules", "FormalConjectures.ErdosProblems.864,Mathlib"],
            )
            with patch.object(main, "lean", srv, create=True), \
                    patch.dict(main.source_roots, {"memo": str(proj)}), \
                    patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                r = await main.check(str(work), only=["target_thm"], suggest=False)
            self.assertTrue(r["passed"], r)
            self.assertEqual(r["environment"], "own_imports")
            self.assertEqual(r["memo_overlay"], ["AquiferMemo.Child", "AquiferMemo.Parent"])
            self.assertEqual(seen_mods[0], ("FormalConjectures.ErdosProblems.864", "Mathlib"))
            self.assertLess(seen_files[0].index("theorem child_new"), seen_files[0].index("theorem parent_thm"))
            self.assertEqual(r["decl_counts"], {"L1": 1})

    def test_neutralize_module_docstrings_preserves_strings_comments_and_lines(self):
        src = "\n".join([
            "/-! top doc -/",
            "/-!-/",
            'def s : String := "/-! in string -/"',
            "def c : Char := '\"'",
            'def s2 : String := "/-! after char quote -/"',
            "-- /-! in line comment",
            "/- outer /-! nested -/ -/",
            "/-- doc /-! nested -/ -/",
            "def «/-!» : Nat := 0",
            "/-!",
            "multi-line section doc",
            "-/",
        ])
        out = main._neutralize_module_docstrings(src)
        self.assertEqual(out.count("\n"), src.count("\n"))
        lines = out.split("\n")
        self.assertEqual(lines[0], "/-  top doc -/")
        self.assertEqual(lines[1], "/- -/")
        self.assertEqual(lines[2], 'def s : String := "/-! in string -/"')
        self.assertEqual(lines[4], 'def s2 : String := "/-! after char quote -/"')
        self.assertEqual(lines[5], "-- /-! in line comment")
        self.assertEqual(lines[6], "/- outer /-! nested -/ -/")
        self.assertEqual(lines[7], "/-- doc /-! nested -/ -/")
        self.assertEqual(lines[8], "def «/-!» : Nat := 0")
        self.assertEqual(lines[9], "/- ")

    async def test_check_overlay_neutralizes_memo_module_docstrings_keeping_work_lines(self):
        from pathlib import Path
        with tempfile.TemporaryDirectory() as d:
            proj = Path(d) / "served"
            memo_src = Path(d) / "Memo"
            proj.mkdir()
            memo_src.mkdir()
            os.symlink(memo_src, proj / "AquiferMemo")
            (memo_src / "DocTopic.lean").write_text(
                "import Mathlib.Tactic\n\n"
                "/-! memo top doc -/\n\n"
                "namespace AquiferMemo\n"
                "/-! memo section doc -/\n"
                "theorem doc_helper : True := trivial\n"
                "end AquiferMemo\n",
                encoding="utf-8",
            )
            work = Path(d) / "Work.lean"
            work.write_text(
                "import Mathlib\n"
                "import AquiferMemo.DocTopic\n\n"
                "/-! work doc -/\n\n"
                "theorem work_thm : True := by\n"
                "  norm_num\n",
                encoding="utf-8",
            )
            captured = {}

            def answer(req):
                captured.update(req)
                lines = req["file"].split("\n")
                norm_ln = next(i + 1 for i, l in enumerate(lines) if "norm_num" in l)
                return {
                    "ok": True,
                    "passed": False,
                    "messages": [{"severity": "error", "line": norm_ln, "column": 2, "text": "unsolved goals"}],
                    "decls": [{"name": "work_thm", "kind": "theorem", "line": norm_ln - 1, "trust": "rejected", "axioms": []}],
                }

            srv = SimpleNamespace(project=str(proj), served_modules=["Mathlib", "AquiferMemo"], request=AsyncMock(side_effect=answer))
            with patch.object(main, "lean", srv, create=True), \
                    patch.dict(main.source_roots, {"memo": str(proj)}), \
                    patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                r = await main.check(str(work), only=["work_thm"], suggest=False)
            self.assertEqual(r["memo_overlay"], ["AquiferMemo.DocTopic"])
            before_sec, rest = captured["file"].split("section\n", 1)
            memo_block, work_tail = rest.split("end\n", 1)
            self.assertIn("/-! work doc -/", before_sec)
            self.assertNotIn("/-!", memo_block)
            self.assertIn("/-  memo top doc -/", memo_block)
            self.assertIn("/-  memo section doc -/", memo_block)
            self.assertNotIn("/-! work doc -/", work_tail)
            self.assertEqual([m["line"] for m in r["messages"]], [7])

    def test_split_leading_module_doc_cases(self):
        # Leading whitespace, line comments, and plain/nested block comments precede the top /-!
        body = (
            "\n-- header note\n"
            "/- plain /-! ignored -/ comment -/\n"
            "/-!\n# Title\n-/\n\n"
            "theorem t : True := trivial\n"
        )
        prefix, rest = main._split_leading_module_doc(body)
        self.assertEqual(
            prefix,
            "\n-- header note\n/- plain /-! ignored -/ comment -/\n/-!\n# Title\n-/\n",
        )
        self.assertEqual(rest, "\ntheorem t : True := trivial\n")

        # Same-line code after `-/` splits immediately after `-/` without inventing a newline in `work`
        inline_body = "/-! inline -/ theorem t : True := trivial\n"
        p2, r2 = main._split_leading_module_doc(inline_body)
        self.assertEqual(p2, "/-! inline -/")
        self.assertEqual(r2, " theorem t : True := trivial\n")

        # Declaration doc comment `/--` or command before `/-!` means no leading module doc
        self.assertEqual(main._split_leading_module_doc("/-- decl -/\n/-! late -/\n"), ("", "/-- decl -/\n/-! late -/\n"))
        self.assertEqual(main._split_leading_module_doc("theorem a : True := trivial\n/-! late -/\n"), ("", "theorem a : True := trivial\n/-! late -/\n"))
        self.assertEqual(main._split_leading_module_doc("/-! unclosed\n"), ("", "/-! unclosed\n"))

    async def test_check_overlay_hoists_work_module_doc_before_sections_and_maps_lines(self):
        from pathlib import Path
        with tempfile.TemporaryDirectory() as d:
            proj = Path(d) / "served"
            memo_src = Path(d) / "Memo"
            proj.mkdir()
            memo_src.mkdir()
            os.symlink(memo_src, proj / "AquiferMemo")
            (memo_src / "A.lean").write_text(
                "import Mathlib.Tactic\n/-! A doc -/\nnamespace AquiferMemo\ntheorem a_ok : True := trivial\nend AquiferMemo\n",
                encoding="utf-8",
            )
            (memo_src / "B.lean").write_text(
                "import AquiferMemo.A\n/-! B doc -/\nnamespace AquiferMemo\ntheorem b_ok : True := a_ok\nend AquiferMemo\n",
                encoding="utf-8",
            )
            work = Path(d) / "Work.lean"
            work_lines = [
                "import Mathlib",                        # 1
                "import AquiferMemo.B",                  # 2
                "",                                      # 3
                "-- leading comment",                    # 4
                "/-!",                                   # 5
                "# Work Doc",                            # 6
                "-/",                                    # 7
                "",                                      # 8
                "/-! dup doc -/",                        # 9
                "theorem skipped_w : True := AquiferMemo.b_ok",  # 10
                "theorem target_w : True := by",         # 11
                "  exact skipped_w",                     # 12
            ]
            work.write_text("\n".join(work_lines) + "\n", encoding="utf-8")
            captured = {}

            def answer(req):
                captured.update(req)
                lines = req["file"].split("\n")
                doc_ln = next(i + 1 for i, l in enumerate(lines) if "# Work Doc" in l)
                dup_ln = next(i + 1 for i, l in enumerate(lines) if "/-! dup doc -/" in l)
                skip_ln = next(i + 1 for i, l in enumerate(lines) if "theorem skipped_w" in l)
                err_ln = next(i + 1 for i, l in enumerate(lines) if "exact skipped_w" in l)
                return {
                    "ok": True,
                    "passed": False,
                    "messages": [
                        {"severity": "warning", "line": doc_ln, "column": 0, "text": "doc note"},
                        {"severity": "warning", "line": dup_ln, "column": 0, "text": "This file has more than one module docstring"},
                        {"severity": "warning", "line": skip_ln, "column": 0, "text": "declaration uses `sorry`"},
                        {"severity": "error", "line": err_ln, "column": 2, "text": "type mismatch"},
                    ],
                    "decls": [
                        {"name": "skipped_w", "kind": "theorem", "line": skip_ln, "trust": "rejected", "axioms": ["sorryAx"]},
                        {"name": "target_w", "kind": "theorem", "line": err_ln - 1, "trust": "rejected", "axioms": [], "skipped_deps": ["skipped_w"]},
                    ],
                }

            srv = SimpleNamespace(project=str(proj), served_modules=["Mathlib", "AquiferMemo"], request=AsyncMock(side_effect=answer))
            with patch.object(main, "lean", srv, create=True), \
                    patch.dict(main.source_roots, {"memo": str(proj)}), \
                    patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                r = await main.check(str(work), only=["target_w"], suggest=False)
            self.assertEqual(r["memo_overlay"], ["AquiferMemo.A", "AquiferMemo.B"])
            self.assertTrue(
                captured["file"].startswith("import Mathlib\nimport Mathlib.Tactic\n/-!\n# Work Doc\n-/\nsection\n"),
                captured["file"],
            )
            self.assertEqual([m["line"] for m in r["messages"]], [6, 9, 12])
            self.assertEqual(r["skipped_proofs"], 1)
            self.assertEqual(r["skipped_deps"], ["skipped_w"])

    async def test_source_search_skips_lean_when_stamp_stale_after_memo_sync(self):
        from aquifer_mcp.lean import LeanServer
        with tempfile.TemporaryDirectory() as d:
            fc_keys = os.path.join(d, "fc-keys.ndjson")
            fc_sources = os.path.join(d, "fc-sources.ndjson")
            memo_keys = os.path.join(d, "memo-keys.ndjson")
            with open(fc_keys, "w", encoding="utf-8") as f:
                f.write(json.dumps({
                    "n": ["Erdos133", "erdos_133", "variants", "lower_bound"],
                    "mod": ["FormalConjectures", "ErdosProblems", "133"],
                    "h0": "h0:stmt:dead133",
                }) + "\n")
            with open(fc_sources, "w", encoding="utf-8") as f:
                f.write(json.dumps({
                    "n": ["Erdos133", "erdos_133", "variants", "lower_bound"],
                    "role": "problem",
                    "sources": [{"id": "erdos:133", "via": "name"}],
                }) + "\n")
            with open(memo_keys, "w", encoding="utf-8") as f:
                f.write("{}\n")
            srv = LeanServer(d, "serve", [], watch=[fc_keys, memo_keys])
            srv.proc = SimpleNamespace(returncode=None)  # simulate live process before refresh()
            srv.request = AsyncMock(side_effect=AssertionError("lean.request must not be called"))
            # Simulate memo_sync.py updating memo-keys.ndjson
            os.utime(memo_keys, (os.stat(memo_keys).st_mtime + 10, os.stat(memo_keys).st_mtime + 10))
            self.assertTrue(srv.is_busy())
            served_docs = [{
                "name": "Erdos133.erdos_133.variants.lower_bound", "id": "v0:stmt:dead133",
                "corpus": "formal-conjectures", "module": "FormalConjectures.ErdosProblems.«133»",
                "role": "problem", "status": "unproven", "trust": "rejected",
                "axioms": ["sorryAx"], "sources": ["erdos:133"],
            }]
            async def passthrough(r, source, detail=True):
                return r
            with patch.object(main, "lean", srv, create=True), \
                    patch.object(main.nl_index, "served_docs", served_docs), \
                    patch.object(main.nl_index, "served_version", srv.version), \
                    patch.object(main, "corpus_specs", [("formal-conjectures", fc_keys, fc_sources, d)]), \
                    patch.object(main, "attach_prior_art", side_effect=passthrough):
                r = await main.search(source="erdos:133", name="lower_bound")
            self.assertTrue(r["ok"], r)
            self.assertEqual(r["statements"][0]["name"], "Erdos133.erdos_133.variants.lower_bound")
            self.assertEqual(r["statements"][0]["status"], "unproven")
            self.assertNotIn("note", r)
            srv.request.assert_not_awaited()

    async def test_unproven_and_memo_targets_use_nl_cache_while_lean_busy(self):
        from aquifer_mcp.nl import NLIndex
        with tempfile.TemporaryDirectory() as d:
            cache_path = os.path.join(d, "nl.sqlite")
            memo_root = os.path.join(d, "served")
            os.makedirs(os.path.join(memo_root, "AquiferMemo"))
            with open(os.path.join(memo_root, "AquiferMemo", "SimpleGraph.lean"), "w", encoding="utf-8") as f:
                f.write("import Mathlib\n/-! Graph diameter and degree bounds. -/\n"
                        "namespace AquiferMemo\n/-- Moore bound. -/\ntheorem moore_bound : True := trivial\nend AquiferMemo\n")
            docs = [
                {"name": "Erdos138.monoAP_guarantee_set_nonempty", "id": "v0:stmt:138",
                 "corpus": "formal-conjectures", "module": "FormalConjectures.ErdosProblems.«138»",
                 "role": "problem", "status": "unproven", "trust": "rejected",
                 "axioms": ["sorryAx"], "sources": ["erdos:138"],
                 "type": "True", "doc": "Graph diameter degree bound.", "module_doc": "", "dep_docs": []},
                {"name": "AquiferMemo.moore_bound", "id": "v0:stmt:200",
                 "corpus": "memo", "module": "AquiferMemo.SimpleGraph",
                 "role": "memo", "status": "proved", "trust": "L1",
                 "axioms": ["propext"], "sources": [], "type": "True",
                 "doc": "Moore bound.", "module_doc": "Graph diameter.", "dep_docs": []},
            ]
            warm = SimpleNamespace(
                _stamp=lambda: ("v1",), version=("v1",), is_busy=lambda **kw: False,
                refresh=AsyncMock(return_value=("v1",)),
                request=AsyncMock(return_value={"ok": True, "docs": docs, "next": 2, "done": True}),
            )
            idx_warm = NLIndex(mathlib=False, cache_path=cache_path)
            await idx_warm.ensure_served(warm)
            idx_warm.db.close()

            busy = SimpleNamespace(
                _stamp=lambda: ("v1",), version=("v1",), is_busy=lambda **kw: True,
                refresh=AsyncMock(side_effect=AssertionError("must not refresh")),
                request=AsyncMock(side_effect=AssertionError("must not request")),
            )
            idx_cold = NLIndex(mathlib=False, cache_path=cache_path)
            try:
                with patch.object(main, "lean", busy, create=True), \
                        patch.object(main, "nl_index", idx_cold), \
                        patch.object(main, "categories", {"Erdos138.monoAP_guarantee_set_nonempty": "research solved"}), \
                        patch.object(main, "external_proofs", {}), \
                        patch.dict(main.source_roots, {"memo": memo_root}):
                    r1 = await main.search(source="erdos:unproven:138")
                    r2 = await main.search(source="memo:targets:SimpleGraph")
                self.assertTrue(r1["ok"], r1)
                self.assertEqual([s["name"] for s in r1["statements"]], ["Erdos138.monoAP_guarantee_set_nonempty"])
                self.assertTrue(r2["ok"], r2)
                self.assertEqual(r2["topic"], "SimpleGraph")
            finally:
                if idx_cold.served_db is not None and idx_cold.served_db is not idx_cold.db:
                    idx_cold.served_db.close()
                if idx_cold.db is not None:
                    idx_cold.db.close()
