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
        # responses still owed by the process to requests whose callers went away (an MCP client
        # that gave up and cancelled the call): the next request reads and drops them first, or
        # it would read the previous request's answer as its own (dogfood/log/2026-12-03-erdos61-bnss23.md
        # friction 11: after one timeout every call timed out)
        self.owed = 0
        self.warming: asyncio.Task | None = None
        self.autowarm = False  # set by the MCP server (`main.setup`); tests start nothing by themselves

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
            self.warm()
        return self.version

    async def start(self) -> None:
        self.proc = await asyncio.create_subprocess_exec(
            *self.cmd, cwd=self.project,
            stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE, stderr=sys.stderr,
            limit=64 * 1024 * 1024, start_new_session=True)
        self.fresh = True  # the first request also waits for the import (Mathlib, corpora)
        self.owed = 0

    def warm(self) -> None:
        """Start the process in the background and wait for its import, so that the next request
        does not pay for it: a cold start takes about 100 s with Mathlib, the corpora and the memo,
        longer than a client waits for one call (bnss23 friction 11, 13). Called when the MCP server
        starts and after a timeout stopped the process."""
        if not self.autowarm or (self.warming is not None and not self.warming.done()):
            return
        try:
            self.warming = asyncio.get_running_loop().create_task(self._warm())
        except RuntimeError:  # no event loop (tests that drive the module directly)
            self.warming = None

    async def _warm(self) -> None:
        try:
            await self.request({"op": "decl_brief", "names": ["Nat"]})
        except Exception:  # a failure shows up again on the next real request
            pass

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
            limit = TIMEOUT + (180 if self.fresh else 0)
            try:
                while self.owed:  # answers to cancelled requests
                    if not await asyncio.wait_for(self.proc.stdout.readline(), limit):
                        break
                    self.owed -= 1
            except asyncio.TimeoutError:
                await self.stop()
                await self.start()
                limit = TIMEOUT + 180
            self.proc.stdin.write((json.dumps(req, ensure_ascii=False) + "\n").encode())
            await self.proc.stdin.drain()
            try:
                line = await asyncio.wait_for(self.proc.stdout.readline(), limit)
                self.fresh = False
            except asyncio.TimeoutError:
                await self.stop()
                self.warm()
                return {"ok": False, "error": f"timeout: the request took more than {limit:.0f} s and was "
                        "stopped; the server is restarting in the background (about 2 minutes). For `check` "
                        "of a long file, pass `only` (the declarations you changed) so that the other proofs "
                        "are not elaborated; avoid long `#eval` or `decide` computations."}
            except asyncio.CancelledError:
                # the caller went away: the process still answers this request later
                if self.proc is not None and self.proc.returncode is None:
                    self.owed += 1
                raise
            if not line:
                self.proc = None
                return {"ok": False, "error": "the Lean server exited; it will be restarted on the next request"}
            return json.loads(line)
