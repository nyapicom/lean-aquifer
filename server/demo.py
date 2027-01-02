"""Build a small searchable corpus and exercise Aquifer over stdio, without a model."""
import asyncio
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

SERVER = Path(__file__).resolve().parent
ROOT = SERVER.parent
LEAN = ROOT / "lean"
BIN = LEAN / ".lake/build/bin"
OUT = ROOT / "build/demo"
sys.path.insert(0, str(ROOT / "ingest"))
from external_catalog_sync import parse_lean_file

GRAPH_QUERY = "reduce chromatic number of an infinite graph to a finite subgraph"
PAIR_QUERY = "bound the sum by twice the common upper bound"
PROOF = """import AquiferDemo

theorem task {{a b c d n : Nat}} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n) :
    (a + b) + (c + d) ≤ 2 * (2 * n) :=
  {lemma} ({lemma} ha hb) ({lemma} hc hd)
"""


def prepare():
    OUT.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lake", "env", BIN / "aquifer-keys", "-", "AquiferDemo",
                    OUT / "names.ndjson", OUT / "keys.ndjson", "--collect", "--l2",
                    "--local", OUT / "local.ndjson"], cwd=LEAN, check=True)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    toolchain = (LEAN / "lean-toolchain").read_text().strip()
    with (OUT / "sources.ndjson").open("w", encoding="utf-8") as sources, \
            (OUT / "provenance.ndjson").open("w", encoding="utf-8") as provenance:
        for line in (OUT / "names.ndjson").read_text(encoding="utf-8").splitlines():
            n = json.loads(line)["n"]
            print(json.dumps({"n": n, "role": "memo", "sources": []}), file=sources)
            print(json.dumps({"n": ".".join(n), "file": "lean/AquiferDemo.lean",
                              "from": "Aquifer quickstart (Codex, 2027-01-02), lake build",
                              "commit": revision, "env": {"lean": toolchain}}), file=provenance)

    # Local source navigation only. No Mathlib build, no inferred verification status.
    now = datetime.now(timezone.utc).isoformat()
    with (OUT / "catalog.ndjson").open("w", encoding="utf-8") as output:
        for path in sorted((ROOT / "dogfood/Memo").glob("*.lean")):
            entries, _ = parse_lean_file(
                path.read_text(encoding="utf-8"), repo="nyapicom/lean-aquifer", commit=revision,
                path=path.relative_to(ROOT).as_posix(), license_id="Apache-2.0",
                lean_toolchain=toolchain, topic=path.stem, fetched_at=now)
            for entry in entries:
                print(json.dumps(entry), file=output)


def serve():
    if not (OUT / "keys.ndjson").is_file():
        sys.exit("Run 'sh demo.sh' in the repository first.")
    args = ["-m", "aquifer_mcp.main", "--project", str(LEAN), "--modules", "AquiferDemo",
            "--serve-bin", str(BIN / "aquifer-serve"), "--corpus", "demo",
            str(OUT / "keys.ndjson"), str(OUT / "sources.ndjson"), str(LEAN),
            "--local", str(OUT / "local.ndjson"), "--provenance", str(OUT / "provenance.ndjson"),
            "--external-catalog", str(OUT / "catalog.ndjson"), "--attempts", str(OUT / "attempts.sqlite")]
    os.chdir(SERVER)
    # A catalog-only query may finish before a background Lean warmup writes its greeting.
    os.environ.update(AQUIFER_MCP_TOOLS="search,get,check,verify", AQUIFER_CALL_LOG="off", AQUIFER_WARM="off",
                      AQUIFER_NL_SEARCH="on", AQUIFER_NL_MATHLIB="off")
    os.execv(sys.executable, [sys.executable, *args])


async def demo(client):
    async def call(name, **kwargs):
        result = await client.call_tool(name, kwargs)
        text = result.content[0].text
        if result.isError:
            raise RuntimeError(text)
        data = json.loads(text)
        if not data.get("ok"):
            raise RuntimeError(data)
        return data

    print(f'1. Search the local source catalog: "{GRAPH_QUERY}"')
    hits = (await call("search", query=GRAPH_QUERY)).get("external_catalog", [])
    graph = next((h for h in hits if h["name"] == "AquiferMemo.exists_finite_subgraph_not_colorable"), None)
    if not graph:
        raise RuntimeError(f"Missing Erdős #110 lemma: {hits}")
    print(f'   {graph["name"]} (source only, not compiled)\n   {graph["url"]}')
    print(f'2. Search the compiled examples: "{PAIR_QUERY}"')
    hits = (await call("search", query=PAIR_QUERY, proved_only=True))["results"]
    if not hits or hits[0]["name"] != "AquiferDemo.pair_capacity":
        raise RuntimeError(f"Unexpected search results: {hits}")
    proof = PROOF.format(lemma=hits[0]["name"])
    print(f"3. Reuse the two-group bound three times for four groups:\n\n{proof}")
    for tool in ("check", "verify"):
        result = await call(tool, file=proof)
        if not result.get("passed") or (tool == "verify" and result.get("trust") != "L1"):
            raise RuntimeError(result)
        print(f"   {tool}: passed")
    print("Aquifer demo passed (L1)")


async def main():
    prepare()
    server = {"command": sys.executable, "args": ["-I", str(SERVER / "demo.py"), "--stdio"]}
    async with stdio_client(StdioServerParameters(**server)) as (r, w), ClientSession(r, w) as client:
        await client.initialize()
        await demo(client)
    path = OUT / "mcp.json"
    path.write_text(json.dumps({"mcpServers": {"aquifer": server}}, indent=2) + "\n", encoding="utf-8")
    print(f"MCP config: {path}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdio"]:
        serve()
    if sys.argv[1:]:
        sys.exit("Usage: demo.py [--stdio]")
    asyncio.run(main())
