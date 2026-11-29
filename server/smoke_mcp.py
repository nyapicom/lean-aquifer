"""Check the built server over stdio without a corpus or model account."""
import asyncio
import json
from pathlib import Path
import sys
import tempfile

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client


async def main():
    directory = Path(__file__).resolve().parent
    project = directory.parent / "lean"
    with tempfile.TemporaryDirectory() as temp:
        config = StdioServerParameters(command=sys.executable, cwd=str(directory), args=[
            "-m", "aquifer_mcp.main", "--project", str(project), "--modules", "Init",
            "--serve-bin", str(project / ".lake/build/bin/aquifer-serve"),
            "--attempts", str(Path(temp) / "attempts.sqlite")])
        async with stdio_client(config) as (reader, writer), ClientSession(reader, writer) as client:
            await client.initialize()
            response = await client.call_tool("check", {"file": "theorem task : True := True.intro"})
            if response.isError or not json.loads(response.content[0].text)["passed"]:
                raise RuntimeError(response.content)
            print("MCP check passed")


if __name__ == "__main__":
    asyncio.run(main())
