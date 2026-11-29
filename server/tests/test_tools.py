import asyncio
import unittest
from types import SimpleNamespace
from unittest.mock import AsyncMock, patch

from aquifer_mcp import main


class ToolTests(unittest.IsolatedAsyncioTestCase):
    async def test_check_suggestions_default_and_opt_out(self):
        server = SimpleNamespace(request=AsyncMock(return_value={"ok": True}))
        with patch.object(main, "lean", server, create=True):
            with patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "on", "AQUIFER_NL_SEARCH": "on"}):
                await main.check("source")
                server.request.assert_awaited_with({"op": "check", "file": "source", "suggest": True, "goal_text": True})
                await main.check("source", suggest=False)
                server.request.assert_awaited_with({"op": "check", "file": "source", "suggest": False, "goal_text": False})
            with patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "on", "AQUIFER_NL_SEARCH": "off"}):
                await main.check("source")
                server.request.assert_awaited_with({"op": "check", "file": "source", "suggest": True, "goal_text": False})
            with patch.dict("os.environ", {"AQUIFER_CHECK_SUGGESTIONS": "off"}):
                await main.check("source", suggest=True)
                server.request.assert_awaited_with({"op": "check", "file": "source", "suggest": False, "goal_text": False})

    async def test_verify_releases_resident_environment(self):
        server = SimpleNamespace(lock=asyncio.Lock(), stop=AsyncMock(),
                                 project="project", serve_bin="binary")

        async def audited(*args):
            server.stop.assert_awaited_once()
            self.assertTrue(server.lock.locked())
            self.assertEqual(args, ("project", "binary", "source", "Example.task"))
            return {"passed": True}

        with patch.object(main, "lean", server, create=True), patch.object(main, "verify_file", side_effect=audited):
            self.assertEqual(await main.verify("source", "Example.task"), {"passed": True})
        self.assertFalse(server.lock.locked())


if __name__ == "__main__":
    unittest.main()
