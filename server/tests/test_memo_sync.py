"""Integration test of the memo sync's key step: first run `cd lean && lake test && lake build aquifer-serve`
(and `lake build aquifer-keys`)."""
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "lean"
KEYS = PROJECT / ".lake/build/bin/aquifer-keys"


@unittest.skipUnless(KEYS.exists(), "aquifer-keys not built")
class CollectTests(unittest.TestCase):
    def test_collect_writes_names_locals_and_keys_in_one_import(self):
        # fix cycle 21: memo_sync.py imported Mathlib twice (names, then keys); `--collect` does both
        with tempfile.TemporaryDirectory() as d:
            names, local, keys = (str(Path(d) / f) for f in ("names.ndjson", "local.ndjson", "keys.ndjson"))
            subprocess.run(["lake", "env", str(KEYS), "-", "AquiferTest.MemoCollect", names, keys,
                            "--l2", "--collect", "--local", local],
                           cwd=PROJECT, check=True, capture_output=True, text=True)
            got = [json.loads(l) for l in Path(names).read_text().splitlines() if l.strip()]
            self.assertEqual([".".join(g["n"]) for g in got],
                             ["AquiferTest.MemoCollect.double_eq", "AquiferTest.MemoCollect.double_zero"])
            self.assertEqual(got[0]["mod"], ["AquiferTest", "MemoCollect"])
            locs = {".".join(json.loads(l)) for l in Path(local).read_text().splitlines() if l.strip()}
            self.assertIn("AquiferTest.MemoCollect.double", locs)
            self.assertTrue(any(n.startswith("AquiferTest.MemoCollect.double.eq_") for n in locs), locs)
            out = [json.loads(l) for l in Path(keys).read_text().splitlines() if l.strip()]
            self.assertEqual(len(out), 2)
            for o in out:
                self.assertIn("key", o)
                self.assertIn("h2", o)


if __name__ == "__main__":
    unittest.main()
