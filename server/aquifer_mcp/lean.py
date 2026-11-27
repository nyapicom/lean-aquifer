"""The resident Lean process `aquifer-serve` (ADR 0010 §3), driven over JSON Lines."""
import asyncio
import json
import sys


class LeanServer:
    def __init__(self, project: str, serve_bin: str, args: list[str]):
        self.project = project  # the served Lake project (its LEAN_PATH covers Mathlib and the corpora)
        self.cmd = ["lake", "env", serve_bin, *args]
        self.proc: asyncio.subprocess.Process | None = None
        self.lock = asyncio.Lock()

    async def start(self) -> None:
        self.proc = await asyncio.create_subprocess_exec(
            *self.cmd, cwd=self.project,
            stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE, stderr=sys.stderr,
            limit=64 * 1024 * 1024)

    async def request(self, req: dict) -> dict:
        async with self.lock:  # one request at a time: responses come back in order
            if self.proc is None or self.proc.returncode is not None:
                await self.start()
            assert self.proc and self.proc.stdin and self.proc.stdout
            self.proc.stdin.write((json.dumps(req, ensure_ascii=False) + "\n").encode())
            await self.proc.stdin.drain()
            line = await self.proc.stdout.readline()
            if not line:
                self.proc = None
                return {"ok": False, "error": "the Lean server exited; it will be restarted on the next request"}
            return json.loads(line)
