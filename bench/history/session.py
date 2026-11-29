"""Historical pilot tools and common source boundaries (macOS)."""
import json
import sys
from pathlib import Path

from mcp.server.fastmcp import FastMCP

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WORK = ROOT / "ingest/work"
PROJECT = WORK / "history-snapshot"
BIN = WORK / "history-aquifer/.lake/build/bin/aquifer-serve"
DATA = WORK / "history-pilot-v1"
MODULES = ["Mathlib.Topology.Bornology.Absorbs", "Mathlib.GroupTheory.GroupAction.Hom"]
SOURCES = {m: PROJECT / (m.replace(".", "/") + ".lean") for m in MODULES}
sys.path.insert(0, str(ROOT / "server"))
from aquifer_mcp.lean import LeanServer


def profile(toolchain):
    paths = [PROJECT, BIN, DATA / "keys", DATA / "sources", toolchain,
             "/usr/lib", "/System/Library", "/dev"]
    allowed = " ".join("(subpath " + json.dumps(str(p)) + ")" for p in paths)
    return ('(version 1)(allow default)(deny network*)(deny file-write*)'
            '(deny file-read-data (subpath "/Users") (subpath "/Volumes") (subpath "/private"))(allow file-read-data ' + allowed +
            ')(deny file-read-data (regex #"/\\.git(/|$)"))')


def resident():
    args = ["--modules", ",".join(MODULES), "--corpus", "parent",
            str(DATA / "keys"), str(DATA / "sources")]
    server = LeanServer(str(PROJECT), str(BIN), args)
    server.cmd[2:2] = ["sandbox-exec", "-f", str(DATA / "lean.sb")]
    return server


def serve(assisted):
    app = FastMCP("aquifer")
    server = resident()

    @app.tool()
    def text(query: str) -> list:
        """Literal case-insensitive search over the two parent modules. Returns up to 30 lines."""
        return [(m, n, line) for m, path in SOURCES.items()
                for n, line in enumerate(path.read_text().splitlines(), 1)
                if query.casefold() in line.casefold()][:30]

    @app.tool()
    def read(module: str, line: int = 1) -> str:
        """Read up to 60 consecutive lines from either parent module."""
        start = max(0, line - 1)
        return "\n".join(SOURCES[module].read_text().splitlines()[start:start + 60])

    @app.tool()
    async def check(file: str) -> dict:
        """Elaborate a Lean file and return diagnostics."""
        return await server.request({"op": "check", "file": file, "suggest": assisted})

    if assisted:
        @app.tool()
        async def search(goal: str, opens: list[str] | None = None) -> dict:
            """Search parent theorems by a closed Lean proposition."""
            return await server.request({"op": "search", "goal": goal, "opens": opens or [], "limit": 5})
    app.run()


if __name__ == "__main__":
    serve(sys.argv[1] == "aquifer")
