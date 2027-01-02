"""Redaction and pre-commit regression tests. Synthetic values only."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from public_logs import clean_text, public_run
from check_public import findings


class PublicLogs(unittest.TestCase):
    def test_record(self):
        event = "toolu_" + "a" * 20
        uid = "12345678-" + "1234-" * 3 + "000000000000"
        proof = "theorem task : True := True.intro"
        record = {"task": "demo", "calls": [dict(id=event, name="check", input=proof)],
                  "result": dict([("session_id", uid), ("credential_expires_at", "today")],
                                 uuid=uid, duration_ms=45, raw="partial events", result=proof,
                                 usage=dict(input_tokens=12)),
                  "stderr": "att:" + uid, "final_file": proof}
        out = public_run(record)
        self.assertEqual(out["result"], dict(duration_ms=45, result=proof, usage=dict(input_tokens=12)))
        self.assertEqual(out["calls"], [dict(name="check", input=proof)])
        self.assertEqual(out["final_file"], proof)
        self.assertNotIn(uid, json.dumps(out))
        self.assertEqual(out, public_run(out))
        self.assertEqual(public_run({"task": "timeout", "calls": [], "result": dict(raw="private")})["result"], {})
        self.assertEqual(public_run({"task": "legacy", "result": dict(raw="private")})["result"], {})

    def test_paths_and_secrets(self):
        for path in ("/Users" + "/fixture/a", "/home" + "/fixture/a",
                     "C:" + "\\Users\\fixture\\a", "/var/folders" + "/aa/bb/T/a"):
            self.assertTrue(list(findings(path)))
            self.assertNotIn("fixture", clean_text(path))
            self.assertFalse(list(findings(clean_text(path))))
        for prefix in ("ghp_", "sk-ant-", "Bearer ", "API_KEY=", "session_id="):
            self.assertTrue(list(findings(prefix + "b" * 36)), prefix)
        self.assertTrue(list(findings("fixture" + "@example.org")))
        self.assertFalse(list(findings("theorem hf_strictMono.injective by simp")))

    def test_staged_not_worktree(self):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        with tempfile.TemporaryDirectory() as tmp:
            def run(*args):
                return subprocess.run(args, cwd=tmp, env=env, capture_output=True, text=True)

            run("git", "init", "-q").check_returncode()
            script = (sys.executable, "-I", str(ROOT / "tools/check_public.py"))
            file = Path(tmp, "example file.md")
            secret = "ghp_" + "x" * 36
            file.write_text(secret)
            run("git", "add", ".").check_returncode()
            file.write_text("ok")
            blocked = run(*script)
            self.assertNotEqual(blocked.returncode, 0)
            self.assertIn("provider key", blocked.stderr)
            self.assertNotIn(secret, blocked.stderr)
            run("git", "add", ".").check_returncode()
            file.write_text(secret)
            run(*script).check_returncode()
