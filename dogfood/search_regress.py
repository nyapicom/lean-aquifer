"""Run the search regression set (dogfood/search_regressions.jsonl) against the dogfooding server.

Usage: server/.venv/bin/python dogfood/search_regress.py [--config dogfood/mcp.local.json] [-v]

Each line of the set is a natural-language query that came up while proving (with the log it came
from), the names that should be found (`expect`: any of them within the top `within`), and
optionally (or only) name prefixes that must not appear in the top `forbid_within`. The server is started
from the MCP configuration (`python3 dogfood/mcp_config.py`), so this checks the same tools the
prover uses. Exit status 1 when a case fails. About a minute (Lean start and index build).
"""
import argparse
import asyncio
import json
import os
import sys

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

HERE = os.path.dirname(os.path.abspath(__file__))


async def run(config: str, verbose: bool) -> int:
    server = json.load(open(config))["mcpServers"]["aquifer"]
    params = StdioServerParameters(command=server["command"], args=server["args"],
                                   env=os.environ | server.get("env", {}))
    cases = [json.loads(line) for line in open(os.path.join(HERE, "search_regressions.jsonl")) if line.strip()]
    failed = 0
    async with stdio_client(params) as (read, write), ClientSession(read, write) as session:
        await session.initialize()
        for c in cases:
            depth = max(c.get("within", 5), c.get("forbid_within", 0))
            args = {"query": c["query"], "proved_only": True, "limit": depth}
            if c.get("imports"):
                args["imports"] = c["imports"]
            r = await session.call_tool("search", args)
            names = [x["name"] for x in json.loads(r.content[0].text).get("results", [])]
            ranks = [names.index(n) + 1 for n in c.get("expect", []) if n in names[:c.get("within", 5)]]
            bad = [n for n in names[:c.get("forbid_within", 0)]
                   if any(n.startswith(p) for p in c.get("forbid_prefix", []))]
            ok = (bool(ranks) or not c.get("expect")) and not bad
            failed += not ok
            print(f"{'ok  ' if ok else 'FAIL'} rank={min(ranks) if ranks else '-'} {c['query'][:70]}")
            if bad:
                print(f"     forbidden: {bad}")
            if verbose or not ok:
                for i, n in enumerate(names, 1):
                    print(f"     {i}. {n}")
    print(f"{len(cases) - failed}/{len(cases)} passed")
    return 1 if failed else 0


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--config", default=os.path.join(HERE, "mcp.local.json"))
    p.add_argument("-v", "--verbose", action="store_true")
    a = p.parse_args()
    sys.exit(asyncio.run(run(a.config, a.verbose)))


if __name__ == "__main__":
    main()
