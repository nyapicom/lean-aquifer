"""Integration tests: first run `cd lean && lake test && lake build aquifer-serve`."""
import unittest
from pathlib import Path

from aquifer_mcp.verify import verify_file

ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "lean"
SERVE = PROJECT / ".lake/build/bin/aquifer-serve"


class VerifyFileTests(unittest.IsolatedAsyncioTestCase):
    async def verify(self, source, **kwargs):
        return await verify_file(str(PROJECT), str(SERVE), source, **kwargs)

    async def test_valid_proof(self):
        result = await self.verify("theorem task : True := True.intro\n")
        self.assertTrue(result["passed"], result)
        self.assertTrue(result["compiled"])
        self.assertEqual(result["trust"], "L1")

    async def test_import_is_required(self):
        body = "theorem task : AquiferTest.VerifyFixture.marker = 42 := AquiferTest.VerifyFixture.marker_eq\n"
        missing = await self.verify(body)
        self.assertFalse(missing["passed"], missing)
        self.assertFalse(missing["compiled"])
        # Lean's errors as messages with lines (explained like `check`'s by `main.verify`)
        self.assertEqual(missing["messages"][0]["line"], 1, missing)
        complete = await self.verify("import AquiferTest.VerifyFixture\n" + body)
        self.assertTrue(complete["passed"], complete)

    async def test_untrusted_proofs_do_not_pass(self):
        cases = [
            ("axiom invented : False\ntheorem task : False := invented\n", "rejected"),
            ("theorem task : False := by sorry\n", "rejected"),
            ("axiom fake._native.ax : false = true\ntheorem task : false = true := fake._native.ax\n", "unverified"),
            ("axiom Lean.ofReduceBool : False\ntheorem task : False := Lean.ofReduceBool\n", "unverified"),
        ]
        for source, trust in cases:
            with self.subTest(trust=trust, source=source):
                result = await self.verify(source)
                self.assertTrue(result["compiled"], result)
                self.assertFalse(result["passed"], result)
                self.assertEqual(result["trust"], trust)
                self.assertTrue(result["axioms"])

    async def test_forbidden_dependency_is_transitive(self):
        result = await self.verify(
            "theorem hidden : True := True.intro\n"
            "theorem intermediate : True := hidden\n"
            "theorem task : True := intermediate\n", forbidden=["hidden"])
        self.assertFalse(result["passed"], result)
        self.assertTrue(result["uses_forbidden"])

    async def test_target_must_exist_and_be_a_theorem(self):
        imported = await self.verify("import AquiferTest.VerifyFixture\n",
                                     declaration="AquiferTest.VerifyFixture.marker_eq")
        self.assertFalse(imported["passed"], imported)
        self.assertIn("not declared", imported["error"])
        for source in ["theorem unrelated : True := True.intro\n", "def task : Nat := 1\n"]:
            result = await self.verify(source)
            self.assertFalse(result["passed"], result)
            self.assertTrue(result["compiled"])

    async def test_timeout_is_not_success(self):
        from aquifer_mcp.verify import VERIFY_TIMEOUT
        self.assertLess(VERIFY_TIMEOUT, 180)
        result = await self.verify("theorem task : True := True.intro\n", timeout=0.001)
        self.assertFalse(result["passed"], result)
        self.assertTrue(result.get("timed_out"), result)
        self.assertIn("timed out", result["error"])


if __name__ == "__main__":
    unittest.main()
