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

    def test_git_logs_and_copies_pass(self):
        # dogfood/log/2026-12-03-erdos61-bnss23.md friction 14, 16
        for cmd in ['git add dogfood/Memo/InducedDensity.lean && git commit -m "find the head"',
                    "cat >> dogfood/log/x.md <<EOF\nsee dogfood/Memo/A.lean and grep it\nEOF",
                    "cat dogfood/Memo/A.lean > /tmp/repo/A.lean",
                    'sed "s/AquiferMemo/Erdos/" dogfood/Memo/A.lean > ../repo/A.lean',
                    "git log --oneline -1 -- dogfood/Memo/ | head -1"]:
            self.assertFalse(guard.is_lookup(cmd), cmd)
