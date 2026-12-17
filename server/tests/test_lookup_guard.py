import importlib.util
import os
import unittest

PATH = os.path.join(os.path.dirname(__file__), "..", "..", "dogfood", "lookup_guard.py")
spec = importlib.util.spec_from_file_location("lookup_guard", PATH)
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)


class LookupGuardTests(unittest.TestCase):
    def test_lookups_of_served_sources_and_memo_are_blocked(self):
        for cmd in ["grep -rn foo dogfood/Memo", "cd ingest/work/served && grep -rn foo .",
                    "sed -n 1,20p .lake/packages/mathlib/Mathlib/Order/X.lean",
                    "find dogfood/Memo -name '*.lean' | xargs grep foo", "cat dogfood/Memo/A.lean | head -5",
                    "grep foo dogfood/Memo/A.lean 2>/dev/null"]:
            self.assertTrue(guard.is_lookup(cmd), cmd)

    def test_reading_back_a_memo_write_passes(self):
        # erdos70 / erdos78 friction 8: a move into the memo followed by a check of the result
        for cmd in ["python3 - <<'EOF'\nopen('dogfood/Memo/Ramsey.lean','a').write(x)\nEOF\n"
                    "sed -n 1,20p dogfood/Memo/Ramsey.lean",
                    "python3 move.py >> dogfood/Memo/Ramsey.lean && tail -5 dogfood/Memo/Ramsey.lean",
                    "sed -i '' 's/a/b/' dogfood/Memo/A.lean && grep -n b dogfood/Memo/A.lean"]:
            self.assertFalse(guard.is_lookup(cmd), cmd)
        # still a lookup: no write, or reading Mathlib in the same command
        for cmd in ["python3 move.py && sed -n 1,20p dogfood/Memo/Ramsey.lean",
                    "echo x >> dogfood/Memo/A.lean && grep foo .lake/packages/mathlib/Mathlib/X.lean"]:
            self.assertTrue(guard.is_lookup(cmd), cmd)

    def test_git_logs_and_copies_pass(self):
        # dogfood/log/2026-12-03-erdos61-bnss23.md friction 14, 16
        for cmd in ['git add dogfood/Memo/InducedDensity.lean && git commit -m "find the head"',
                    "cat >> dogfood/log/x.md <<EOF\nsee dogfood/Memo/A.lean and grep it\nEOF",
                    "cat dogfood/Memo/A.lean > /tmp/repo/A.lean",
                    'sed "s/AquiferMemo/Erdos/" dogfood/Memo/A.lean > ../repo/A.lean',
                    "git log --oneline -1 -- dogfood/Memo/ | head -1"]:
            self.assertFalse(guard.is_lookup(cmd), cmd)

    def test_memo_only_reads_point_to_the_read_tool(self):
        # dogfood/log/2026-12-11-erdos80-books.md, Finish
        self.assertTrue(guard.memo_only("sed -n 900,980p dogfood/Memo/Counting.lean"))
        self.assertFalse(guard.memo_only("grep foo dogfood/Memo/A.lean .lake/packages/mathlib/Mathlib/X.lean"))
        self.assertFalse(guard.memo_only("grep foo .lake/packages/mathlib/Mathlib/X.lean"))

    def test_reads_that_are_not_lemma_searches_pass(self):
        # fix cycle 22: dogfood/log/2026-12-16-erdos89-grid.md friction 16 (count of a memo file),
        # 2026-12-16-erdos90-lattice.md friction 19 and 2026-12-11-erdos82-upper.md friction 19
        # (transcribing the upstream statement, reading served's lean-toolchain)
        s = "ingest/work/served/FormalConjectures/ErdosProblems/90.lean"
        for cmd in ["grep -c '^theorem' dogfood/Memo/Packing.lean",
                    "grep '^theorem' dogfood/Memo/Packing.lean | wc -l",
                    "grep -rc '^theorem' dogfood/Memo",
                    f"cat {s} > ../erdos90-lattice-reduction/Erdos90Lattice/Basic.lean",
                    f"cp {s} ../erdos90-lattice-reduction/",
                    f"cat {s} | wc -l",
                    "cat ingest/work/served/lean-toolchain",
                    "head -3 .lake/packages/mathlib/lake-manifest.json"]:
            self.assertFalse(guard.is_lookup(cmd), cmd)
        # still lookups: a search or a count of a pattern over Mathlib or the corpora, showing a served file
        m = ".lake/packages/mathlib/Mathlib"
        for cmd in [f"grep -rn addHaar_closedBall {m}",
                    f"grep -c addHaar_closedBall {m}/MeasureTheory/Measure/Lebesgue/Basic.lean",
                    f"grep -rl foo {m} | wc -l", f"cat {m}/X.lean | grep foo | wc -l",
                    f"grep -c foo dogfood/Memo/A.lean {m}/X.lean",
                    f"cat {s}", f"sed -n '/def unitDistNum/,/^$/p' {s}",
                    "cd ingest/work/served && cat lean-toolchain && grep -rn foo ."]:
            self.assertTrue(guard.is_lookup(cmd), cmd)

    def test_copy_marker_passes(self):
        s = "ingest/work/served/FormalConjectures/ErdosProblems/90.lean"
        self.assertTrue(guard.BYPASS.search(f"sed -n '/def unitDistNum/,/^$/p' {s} # aquifer-copy: Basic.lean"))
        self.assertIn("aquifer-copy", guard.MESSAGE)

    def test_xargs_over_guarded_file_lists_is_a_lookup(self):
        # fix cycle 22: the file list may come from a command that is not a lookup itself
        m = ".lake/packages/mathlib/Mathlib"
        for cmd in [f"ls {m}/Order/*.lean | xargs grep foo", f"echo {m}/X.lean | xargs -n 1 grep foo",
                    "git ls-files dogfood/Memo | xargs grep foo", f"find {m} | xargs grep foo"]:
            self.assertTrue(guard.is_lookup(cmd), cmd)
        self.assertFalse(guard.is_lookup("git ls-files dogfood/Memo | xargs wc -l"))

    def test_antigravity_hook_contract(self):
        # Blocked run_command and read_file return {"decision": "deny", "reason": ...}
        res = guard.evaluate({"toolCall": {"name": "run_command", "args": {"CommandLine": "grep -rn foo dogfood/Memo/Sidon.lean"}}})
        self.assertEqual(res["decision"], "deny")
        self.assertIn("Read", res["reason"])
        res_ok = guard.evaluate({"toolCall": {"name": "run_command", "args": {"CommandLine": "git status -sb"}}})
        self.assertEqual(res_ok, {})
        res_rd = guard.evaluate({"toolCall": {"name": "read_file", "args": {"Path": "/repo/.lake/packages/mathlib/Mathlib/X.lean"}}})
        self.assertEqual(res_rd["decision"], "deny")
        res_rd_ok = guard.evaluate({"toolCall": {"name": "read_file", "args": {"Path": "/repo/dogfood/Memo/Sidon.lean"}}})
        self.assertEqual(res_rd_ok, {})
