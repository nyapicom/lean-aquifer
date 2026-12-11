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
