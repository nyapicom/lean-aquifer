"""Integration and unit tests for memo_sync.py and aquifer-keys (--collect, --compile, --umbrella).

First run `cd lean && lake test && lake build aquifer-keys && lake build aquifer-serve`.
"""
import importlib.util
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "lean"
KEYS = PROJECT / ".lake/build/bin/aquifer-keys"


def _load_memo_sync():
    spec = importlib.util.spec_from_file_location("memo_sync", ROOT / "dogfood" / "memo_sync.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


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

    def test_collect_mod_locals_matches_locals(self):
        with tempfile.TemporaryDirectory() as d:
            names, local, mod_locals, keys = (
                str(Path(d) / f) for f in ("names.ndjson", "local.ndjson", "mod-locals.ndjson", "keys.ndjson")
            )
            subprocess.run(["lake", "env", str(KEYS), "-", "AquiferTest.MemoCollect", names, keys,
                            "--l2", "--collect", "--local", local, "--mod-locals", mod_locals],
                           cwd=PROJECT, check=True, capture_output=True, text=True)
            locs = [json.loads(l) for l in Path(local).read_text().splitlines() if l.strip()]
            mlocs = [json.loads(l) for l in Path(mod_locals).read_text().splitlines() if l.strip()]
            self.assertEqual(len(locs), len(mlocs))
            self.assertTrue(all(m["mod"] == ["AquiferTest", "MemoCollect"] for m in mlocs))
            self.assertEqual(sorted(locs), sorted(m["n"] for m in mlocs))

    def test_compile_and_umbrella_match_collect(self):
        # fix cycle 23: `--compile` writes .olean and computes keys in one process; `--umbrella`
        # writes an empty umbrella .olean without importing its children
        with tempfile.TemporaryDirectory() as d:
            td = Path(d)
            base_names, base_local, base_keys = (str(td / f) for f in ("b-names", "b-local", "b-keys"))
            subprocess.run(["lake", "env", str(KEYS), "-", "AquiferTest.MemoCollect", base_names, base_keys,
                            "--l2", "--collect", "--local", base_local],
                           cwd=PROJECT, check=True, capture_output=True, text=True)

            out_lib = td / "lib"
            olean = out_lib / "AquiferTest" / "MemoCollect.olean"
            ilean = out_lib / "AquiferTest" / "MemoCollect.ilean"
            c_names, c_local, c_keys = (str(td / f) for f in ("c-names", "c-local", "c-keys"))
            src = PROJECT / "AquiferTest" / "MemoCollect.lean"
            subprocess.run([
                "lake", "env", str(KEYS), "--compile", str(src),
                "AquiferTest.MemoCollect", "AquiferTest.MemoCollect",
                str(olean), c_names, c_local, c_keys,
                "--ilean", str(ilean), "--l2", "-DautoImplicit=false",
            ], cwd=PROJECT, check=True, capture_output=True, text=True)
            self.assertTrue(olean.is_file())
            self.assertTrue(ilean.is_file())
            self.assertEqual(Path(c_names).read_text(), Path(base_names).read_text())
            self.assertEqual(Path(c_local).read_text(), Path(base_local).read_text())
            self.assertEqual(Path(c_keys).read_text(), Path(base_keys).read_text())

            # Umbrella olean importing AquiferTest.MemoCollect (same shape as AquiferMemo)
            umbrella = out_lib / "AquiferTest.olean"
            subprocess.run([str(KEYS), "--umbrella", str(umbrella), "AquiferTest", "AquiferTest.MemoCollect"],
                           cwd=PROJECT, check=True, capture_output=True, text=True)
            self.assertTrue(umbrella.is_file())
            lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"],
                                cwd=PROJECT, check=True, capture_output=True, text=True).stdout.strip()
            env = {**os.environ, "LEAN_PATH": f"{out_lib}:{lp}"}
            u_names, u_local, u_keys = (str(td / f) for f in ("u-names", "u-local", "u-keys"))
            subprocess.run([str(KEYS), "-", "AquiferTest", u_names, u_keys,
                            "--l2", "--collect", "--local", u_local],
                           cwd=PROJECT, env=env, check=True, capture_output=True, text=True)
            self.assertEqual(Path(u_names).read_text(), Path(base_names).read_text())
            self.assertEqual(Path(u_local).read_text(), Path(base_local).read_text())
            self.assertEqual(Path(u_keys).read_text(), Path(base_keys).read_text())

    def test_compile_error_does_not_write_olean(self):
        ms = _load_memo_sync()
        with tempfile.TemporaryDirectory() as d:
            td = Path(d)
            bad = td / "BadMemo.lean"
            bad.write_text("namespace AquiferTest\ntheorem broken : Nat := \"oops\"\nend AquiferTest\n")
            olean = td / "BadMemo.olean"
            p = subprocess.run([
                "lake", "env", str(KEYS), "--compile", str(bad),
                "AquiferTest.BadMemo", "AquiferTest",
                str(olean), str(td / "n"), str(td / "l"), str(td / "k"), "--l2",
            ], cwd=PROJECT, capture_output=True, text=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertFalse(olean.exists())
            errs = ms._extract_errors(p.stdout + p.stderr)
            self.assertTrue(any("error:" in e for e in errs), p.stdout + p.stderr)


class MemoSyncUnitTests(unittest.TestCase):
    def setUp(self):
        self.ms = _load_memo_sync()

    def test_parse_lean_options(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "lakefile.toml"
            p.write_text(
                'name = "demo"\n'
                "[leanOptions]\n"
                "# comment\n"
                "pp.unicode.fun = true\n"
                "autoImplicit = false # inline\n"
                "weak.linter.style.openClassical = true\n"
                "[[lean_lib]]\n"
                'name = "Foo"\n'
            )
            self.assertEqual(
                self.ms.parse_lean_options(str(p)),
                ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-Dweak.linter.style.openClassical=true"],
            )

    def test_dependency_propagation_and_topo_order(self):
        with tempfile.TemporaryDirectory() as d:
            td = Path(d)
            (td / "Base.lean").write_text("import Mathlib\n")
            (td / "Mid.lean").write_text("import AquiferMemo.Base\n")
            (td / "Top.lean").write_text("import AquiferMemo.Mid\nimport AquiferMemo.Base\n")
            (td / "Other.lean").write_text("import Mathlib\n")
            mods = ["Base", "Mid", "Other", "Top"]
            deps = self.ms.parse_memo_imports(str(td), mods)
            self.assertEqual(deps, {"Base": [], "Mid": ["Base"], "Other": [], "Top": ["Mid", "Base"]})
            dirty = self.ms.dirty_with_dependents({"Base"}, deps)
            self.assertEqual(dirty, {"Base", "Mid", "Top"})
            self.assertEqual(self.ms.topo_order(dirty, deps), ["Base", "Mid", "Top"])

    def test_extract_errors_both_lake_and_lean_formats(self):
        lake_out = (
            "warning: foo\n"
            "error: AquiferMemo/X.lean:3:2: Unknown identifier `bar`\n"
            "  detail line\n"
            "⚠ [1/2] Built AquiferMemo.X\n"
        )
        self.assertEqual(
            self.ms._extract_errors(lake_out),
            ["error: AquiferMemo/X.lean:3:2: Unknown identifier `bar`", "  detail line"],
        )
        lean_out = (
            "AquiferMemo/X.lean:1:0: warning: unused\n"
            "AquiferMemo/X.lean:5:4: error: failed to synthesize Decidable\n"
            "  extra\n"
            "AquiferMemo/X.lean:9:0: info: ok\n"
        )
        self.assertEqual(
            self.ms._extract_errors(lean_out),
            ["AquiferMemo/X.lean:5:4: error: failed to synthesize Decidable", "  extra"],
        )

    def test_memo_sync_uses_future_annotations_for_py39(self):
        src = (ROOT / "dogfood" / "memo_sync.py").read_text(encoding="utf-8")
        self.assertIn("from __future__ import annotations", src)


if __name__ == "__main__":
    unittest.main()
