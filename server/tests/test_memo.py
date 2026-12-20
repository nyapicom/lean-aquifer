import unittest

from aquifer_mcp import memo


class LayoutTests(unittest.TestCase):
    def test_imports_and_append_point_of_the_last_namespace(self):
        # Erdős 65 friction 21・33・39・43・48・49・64・69: a memo's imports and end were read with head/tail
        text = "\n".join([
            "import Mathlib.Tactic", "import AquiferMemo.Counting", "", "/-! doc -/",
            "open Filter", "namespace AquiferMemo", "open SimpleGraph", "variable {V : Type*}",
            "section S", "open Finset", "open Classical in", "theorem a : True := trivial", "end S",
            "end AquiferMemo", "", "namespace AquiferMemo", "open scoped Classical",
            "theorem b : True := trivial", "end AquiferMemo", ""])
        out = memo.layout(text)
        self.assertEqual(out["imports"], ["Mathlib.Tactic", "AquiferMemo.Counting"])
        self.assertEqual(out["lines"], 19)
        self.assertEqual(out["namespace"], "AquiferMemo")
        self.assertEqual(out["opens"], ["open Filter", "open scoped Classical"])
        self.assertEqual(out["append"], {"before_line": 19, "closing": "end AquiferMemo",
                                         "scopes": ["namespace AquiferMemo"],
                                         "open": ["open Filter", "open scoped Classical"], "variable": []})
        self.assertNotIn("open_at_end", out)
        # Erdős 70 friction 8: the header of a file, to start a new topic like it
        self.assertEqual(out["header"], "\n".join(text.split("\n")[:11]))

    def test_layout_exposes_indented_scoped_opens_and_dotted_namespace(self):
        text = "\n".join([
            "import Mathlib.Tactic",
            "namespace AquiferMemo.AnalyticNT",
            "  open scoped BigOperators",
            "  open Filter",
            "theorem a : True := trivial",
            "end AquiferMemo.AnalyticNT",
            "",
        ])
        out = memo.layout(text)
        self.assertEqual(out["namespace"], "AquiferMemo.AnalyticNT")
        self.assertEqual(out["opens"], ["open scoped BigOperators", "open Filter"])
        self.assertEqual(memo.opens_at(text, ["a"]), {"a": ["open scoped BigOperators", "open Filter"]})

    def test_unclosed_scope_is_reported(self):
        out = memo.layout("import Mathlib\nnamespace AquiferMemo\nsection T\ntheorem a : True := trivial\n")
        self.assertEqual(out["open_at_end"], ["namespace AquiferMemo (line 2)", "section T (line 3)"])
        self.assertNotIn("append", out)

    def test_opens_in_effect_at_a_declaration(self):
        # Erdős 70 friction 5: a lemma relied on the work file's `open scoped Classical`
        text = "\n".join(["import Mathlib", "open scoped Classical", "namespace W", "open Finset",
                          "section", "open Filter", "end", "open Nat in", "theorem a : True := trivial",
                          "lemma W.b : True := trivial", "end W"])
        self.assertEqual(memo.opens_at(text, ["a", "W.b", "c"]),
                         {"a": ["open scoped Classical", "open Finset"],
                          "W.b": ["open scoped Classical", "open Finset"]})

    def test_local_definitions_used_by_moved_lemmas(self):
        # Erdős 70 friction 6, 9: `ramsey` is stated with `TripleHom`, which uses `Col`
        text = "\n".join(["import Mathlib", "namespace W", "def Col := ℕ → Bool",
                          "def TripleHom (c : Col) (s : Set ℕ) : Prop :=", "  True",
                          "def OmegaPlus : Type := ℕ", "theorem ramsey (c : Col) : ∃ s, W.TripleHom c s := by",
                          "  sorry", "theorem other : OmegaPlus = ℕ := rfl", "end W"])
        self.assertEqual([d["name"] for d in memo.local_definitions(text, ["ramsey"])], ["W.Col", "W.TripleHom"])
        self.assertEqual(memo.local_definitions(text, ["W.other"])[0]["name"], "W.OmegaPlus")


class TopicTests(unittest.IsolatedAsyncioTestCase):
    async def test_topic_list_gives_a_new_file_skeleton(self):
        import os, tempfile
        root = tempfile.mkdtemp()
        os.makedirs(os.path.join(root, "AquiferMemo"))
        with open(os.path.join(root, "AquiferMemo", "CycleLengths.lean"), "w") as f:
            f.write("import Mathlib\n/-! Memo entries on cycle lengths. -/\nnamespace AquiferMemo\nend AquiferMemo\n")
        r = await memo.listing(None, root, "memo", 10, False)
        self.assertEqual(r["topics"][0]["about"], "Memo entries on cycle lengths.")
        sk = r["new_topic"]["skeleton"]
        self.assertTrue(r["new_topic"]["file"].endswith("AquiferMemo/<Topic>.lean"))
        self.assertIn("namespace AquiferMemo", sk)
        self.assertIn("end AquiferMemo", sk)
        self.assertEqual(memo.layout(sk)["append"]["closing"], "end AquiferMemo")


if __name__ == "__main__":
    unittest.main()
