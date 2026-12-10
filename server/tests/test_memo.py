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
        self.assertEqual(out["append"], {"before_line": 19, "closing": "end AquiferMemo",
                                         "scopes": ["namespace AquiferMemo"],
                                         "open": ["open Filter", "open scoped Classical"], "variable": []})
        self.assertNotIn("open_at_end", out)

    def test_unclosed_scope_is_reported(self):
        out = memo.layout("import Mathlib\nnamespace AquiferMemo\nsection T\ntheorem a : True := trivial\n")
        self.assertEqual(out["open_at_end"], ["namespace AquiferMemo (line 2)", "section T (line 3)"])
        self.assertNotIn("append", out)


if __name__ == "__main__":
    unittest.main()
