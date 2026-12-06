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
