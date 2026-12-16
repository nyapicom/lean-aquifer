import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]


class MCPSessionTest(unittest.TestCase):
    def test_multiple_calls_share_one_connection(self):
        project = ROOT / "lean"
        serve_bin = project / ".lake/build/bin/aquifer-serve"
        if not serve_bin.is_file():
            self.skipTest("build aquifer-serve before running the integration test")
        with tempfile.TemporaryDirectory() as temp:
            config = Path(temp) / "mcp.json"
            config.write_text(json.dumps({"mcpServers": {"aquifer": {
                "command": sys.executable,
                "cwd": str(ROOT / "server"),
                "args": [
                    "-m", "aquifer_mcp.main", "--project", str(project),
                    "--serve-bin", str(serve_bin), "--modules", "Init",
                    "--attempts", str(Path(temp) / "attempts.sqlite"),
                ],
            }}}))
            requests = [
                ["check", {"file": "theorem first : True := True.intro", "suggest": False}],
                ["verify", {"file": "theorem second : True := True.intro", "declaration": "second"}],
            ]
            process = subprocess.run(
                [sys.executable, str(ROOT / "dogfood/mcp_session.py"), "--config", str(config)],
                input="".join(json.dumps(request) + "\n" for request in requests),
                text=True, capture_output=True, timeout=30,
            )
        self.assertEqual(process.returncode, 0, process.stderr)
        responses = [json.loads(line) for line in process.stdout.splitlines()]
        self.assertEqual(len(responses), 2)
        for response in responses:
            self.assertTrue(json.loads(response["content"][0]["text"])["passed"])
        self.assertEqual(process.stderr.count("statements,"), 1, process.stderr)

    def test_type_mismatch_carries_the_signature_of_the_applied_constant(self):
        # `Real.log_pow 2 (m : ℝ)` got only `Real.log_pow 2 sorry` from `library_fixes`, and a
        # curried `Sym2.mk` given a pair only unrelated constants; the signature was the fix
        # (dogfood/log/2026-12-16-erdos89-grid.md 2b-2 friction 2, erdos90-lattice.md friction 11)
        project = ROOT / "lean"
        serve_bin = project / ".lake/build/bin/aquifer-serve"
        if not serve_bin.is_file():
            self.skipTest("build aquifer-serve before running the integration test")
        with tempfile.TemporaryDirectory() as temp:
            config = Path(temp) / "mcp.json"
            config.write_text(json.dumps({"mcpServers": {"aquifer": {
                "command": sys.executable,
                "cwd": str(ROOT / "server"),
                "args": [
                    "-m", "aquifer_mcp.main", "--project", str(project),
                    "--serve-bin", str(serve_bin), "--modules", "Init",
                    "--attempts", str(Path(temp) / "attempts.sqlite"),
                ],
            }}}))
            cases = [
                ("example (a b i : Nat) (h : a ≤ b) : a ^ i ≤ b ^ i := Nat.pow_le_pow_left i h",
                 "Nat.pow_le_pow_left {n m : Nat} (h : n ≤ m) (i : Nat)"),
                ("example : List (Nat × Nat) → List Nat := List.map Nat.add", "Nat.add"),
                ("example (a b : Nat) : Nat := Nat.add (a, b)", "Nat.add"),
            ]
            process = subprocess.run(
                [sys.executable, str(ROOT / "dogfood/mcp_session.py"), "--config", str(config)],
                input="".join(json.dumps(["check", {"file": src}]) + "\n" for src, _ in cases),
                text=True, capture_output=True, timeout=60,
            )
        self.assertEqual(process.returncode, 0, process.stderr)
        responses = [json.loads(json.loads(line)["content"][0]["text"]) for line in process.stdout.splitlines()]
        self.assertEqual(len(responses), len(cases))
        for (_, signature), r in zip(cases, responses):
            error = next(m for m in r["messages"] if m["severity"] == "error")
            self.assertTrue(error.get("signatures", [""])[0].startswith(signature), error)
            for fix in error.get("library_fixes", []):
                self.assertNotIn("sorry", fix["by"], error)
