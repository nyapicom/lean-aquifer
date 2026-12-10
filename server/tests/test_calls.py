import asyncio
import json
import os
import tempfile
import unittest

from aquifer_mcp import calls


class FakeManager:
    async def call_tool(self, name, arguments, context=None, convert_result=False):
        return (name, arguments)


class CallLogTest(unittest.TestCase):
    def test_logs_tool_kind_and_file(self):
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "calls.ndjson")
            m = FakeManager()
            calls.install(m, path)
            calls.install(m, path)  # a reload of the same manager does not log twice
            r = asyncio.run(m.call_tool("search", {"query": "x", "limit": 3}))
            self.assertEqual(r, ("search", {"query": "x", "limit": 3}))
            asyncio.run(m.call_tool("check", {"file": "/w/Erdos70.lean"}, context=None))
            asyncio.run(m.call_tool("check", {"file": "import Mathlib\nexample : True := trivial"}))
            rows = [json.loads(l) for l in open(path)]
            self.assertEqual([(r["tool"], r.get("kind"), r.get("file")) for r in rows],
                             [("search", "query", None), ("check", None, "/w/Erdos70.lean"),
                              ("check", None, None)])

    def test_unwritable_log_does_not_fail_the_call(self):
        m = FakeManager()
        calls.install(m, "/nonexistent-dir/calls.ndjson")
        self.assertEqual(asyncio.run(m.call_tool("get", {"name": "x"})), ("get", {"name": "x"}))


if __name__ == "__main__":
    unittest.main()
