"""Call Aquifer tools over one MCP connection, using JSON Lines on stdin and stdout."""

import argparse
import asyncio
import json
import os
from pathlib import Path
import sys

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

DEFAULT_CONFIG = Path(__file__).with_name("mcp.local.json")


async def run(config: Path) -> int:
    server = json.loads(config.read_text())["mcpServers"]["aquifer"]
    params = StdioServerParameters(
        command=server["command"], args=server.get("args", []),
        env=os.environ | server.get("env", {}), cwd=server.get("cwd"),
    )
    failed = False
    async with stdio_client(params) as (reader, writer), ClientSession(reader, writer) as session:
        await session.initialize()
        while line := await asyncio.to_thread(sys.stdin.readline):
            if not line.strip():
                continue
            try:
                request = json.loads(line)
                if not (
                    isinstance(request, list) and len(request) == 2
                    and isinstance(request[0], str) and isinstance(request[1], dict)
                ):
                    raise ValueError("expected a JSON array [tool, arguments]")
            except ValueError as error:
                print(json.dumps({"error": str(error)}), flush=True)
                failed = True
                continue

            result = await session.call_tool(request[0], request[1])
            failed |= bool(result.isError)
            print(result.model_dump_json(by_alias=True, exclude_none=True), flush=True)
    return int(failed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, default=DEFAULT_CONFIG)
    sys.exit(asyncio.run(run(parser.parse_args().config)))
