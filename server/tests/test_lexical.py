import unittest
from types import SimpleNamespace
from unittest.mock import AsyncMock, patch

from aquifer_mcp import main
from aquifer_mcp.lexical import LexicalIndex


class LexicalTests(unittest.IsolatedAsyncioTestCase):
    async def test_index_retries_failed_page_and_reuses_complete_catalog(self):
        def page(name, done):
            doc = {"name": name, "type": "Even n", "module": "Sample"}
            return {"ok": True, "docs": [doc], "next": 1, "done": done}

        lean = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(side_effect=[
            page("A", False), {"ok": False}, page("A", False), page("B", True)]))
        index = LexicalIndex()
        with self.assertRaises(ValueError):
            await index.search(lean, "Even", 1, set())
        matches = await index.search(lean, "Even", 1, {"A"})
        self.assertEqual([c["name"] for c in matches], ["B"])
        self.assertFalse(matches[0]["proof_checked"])
        self.assertEqual(matches[0]["import"], "Sample")
        self.assertEqual(await index.search(lean, "", 1, set()), [])
        self.assertEqual(lean.request.await_count, 4)

    async def test_auto_skips_lexical_when_proof_checked(self):
        server = SimpleNamespace(refresh=AsyncMock(return_value=()), request=AsyncMock(return_value={
            "ok": True, "candidates": [{"proof_checked": True, "name": "A"}]}))
        with patch.object(main, "lean", server, create=True), patch.object(main.lexical, "search", new_callable=AsyncMock) as search:
            result = await main.search("True")
            self.assertNotIn("related", result)
            search.assert_not_awaited()
