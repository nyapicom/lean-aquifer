"""The resident Lean process `aquifer-serve` (ADR 0010 §3), driven over JSON Lines."""
import asyncio
import json
import os
import signal
import sys

# Wall-clock limit of one request. Heartbeats do not bound everything (interpreted `#eval`, big
# numbers in the kernel), so a request that takes longer kills the process; the next request
# restarts it (about 12 s). docs/spec.md §7: `check` should answer within seconds.
TIMEOUT = float(os.environ.get("AQUIFER_REQUEST_TIMEOUT", "60"))


class LeanServer:
    def __init__(self, project: str, serve_bin: str, args: list[str], watch: list[str] | None = None):
        self.project = project  # the served Lake project (its LEAN_PATH covers Mathlib and the corpora)
        self.serve_bin = serve_bin
        self.cmd = ["lake", "env", serve_bin, *args]
        self.proc: asyncio.subprocess.Process | None = None
        self.lock = asyncio.Lock()
        # corpus files (keys, corpus-local names): when one changes (e.g. `dogfood/memo_sync.py`
        # added a memo entry), the process is restarted and the derived indexes are rebuilt
        self.watch = list(watch or [])
        self.version = self._stamp()

    def _stamp(self) -> tuple:
        return tuple(os.stat(p).st_mtime_ns if os.path.exists(p) else None for p in self.watch)

    async def refresh(self) -> tuple:
        """The version of the corpus files; if they changed, the process restarts on the next
        request. Indexes built from the process compare this version with the one they were built
        from."""
        stamp = self._stamp()
        if stamp != self.version:
            async with self.lock:
                await self.stop()
            self.version = stamp
        return self.version

    async def start(self) -> None:
        self.proc = await asyncio.create_subprocess_exec(
            *self.cmd, cwd=self.project,
            stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE, stderr=sys.stderr,
            limit=64 * 1024 * 1024, start_new_session=True)
        self.fresh = True  # the first request also waits for the import (Mathlib, corpora)

    async def stop(self) -> None:
        if self.proc and self.proc.returncode is None:
            # `lake env` runs the server as a child: kill the whole process group
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            await self.proc.wait()
        self.proc = None

    async def request(self, req: dict) -> dict:
        await self.refresh()
        async with self.lock:  # one request at a time: responses come back in order
            if self.proc is None or self.proc.returncode is not None:
                await self.start()
            assert self.proc and self.proc.stdin and self.proc.stdout
            self.proc.stdin.write((json.dumps(req, ensure_ascii=False) + "\n").encode())
            await self.proc.stdin.drain()
            try:
                limit = TIMEOUT + (180 if self.fresh else 0)
                line = await asyncio.wait_for(self.proc.stdout.readline(), limit)
                self.fresh = False
            except asyncio.TimeoutError:
                await self.stop()
                return {"ok": False, "error": f"timeout: the request took more than {TIMEOUT:.0f} s and was "
                        "stopped (the server restarts on the next request). For `check`, avoid long `#eval` "
                        "or `decide` computations."}
            if not line:
                self.proc = None
                return {"ok": False, "error": "the Lean server exited; it will be restarted on the next request"}
            return json.loads(line)
