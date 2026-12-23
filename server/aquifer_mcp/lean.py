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
# Background cold-start (`_warm`) budget (Mathlib + corpora import can exceed 100 s).
WARM_TIMEOUT = float(os.environ.get("AQUIFER_WARM_TIMEOUT", "240"))
# Max wait for `self.lock` or an in-progress background restart so queued callers fail fast with a
# retryable error instead of piling up past MCP's 3-minute client timeout.
LOCK_TIMEOUT = float(os.environ.get("AQUIFER_LOCK_TIMEOUT", "90"))
# Max wait when a timeout-triggered background restart is already running, so callers fail fast
# with `restarting: True` instead of blocking ~90 s while Mathlib re-imports (~2 minutes).
RESTART_WAIT = float(os.environ.get("AQUIFER_RESTART_WAIT", "1.0"))
# Total per-call wall-clock cap (lock wait + request), strictly below MCP's 3-minute timeout.
CALL_TIMEOUT = float(os.environ.get("AQUIFER_CALL_TIMEOUT", "150"))


class LeanServer:
    def __init__(self, project: str, serve_bin: str, args: list[str], watch: list[str] | None = None):
        self.project = project  # the served Lake project (its LEAN_PATH covers Mathlib and the corpora)
        self.serve_bin = serve_bin
        self.cmd = ["lake", "env", serve_bin, *args]
        self.served_modules = self._parse_modules(args)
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
        self.fresh = False
        # None = full served `aquifer-serve`; tuple = lightweight `own_imports` check worker
        # loaded with only those sorted modules (same single-process memory budget on 16 GB hosts).
        self._mode: tuple[str, ...] | None = None
        self.warming: asyncio.Task | None = None
        self._restart_started_at: float | None = None
        self.autowarm = False  # set by the MCP server (`main.setup`); tests start nothing by themselves

    @staticmethod
    def _parse_modules(args: list[str]) -> list[str]:
        for i, a in enumerate(args):
            if a == "--modules" and i + 1 < len(args):
                return [m.strip() for m in args[i + 1].split(",") if m.strip()]
        return []

    def own_imports_cmd(self, mods: tuple[str, ...]) -> list[str]:
        clean = [".".join(c.strip("«»") for c in m.split(".")) for m in mods]
        return ["lake", "env", self.serve_bin, "--modules", ",".join(clean)]

    def _stamp(self) -> tuple:
        return tuple(os.stat(p).st_mtime_ns if os.path.exists(p) else None for p in self.watch)

    async def refresh(self, *, warm: bool = True) -> tuple:
        """The version of the corpus files; if they changed, the process restarts on the next
        request. Indexes built from the process compare this version with the one they were built
        from."""
        stamp = self._stamp()
        if stamp != self.version:
            async with self.lock:
                await self.stop()
            self.version = stamp
            if warm:
                self.warm()
        return self.version

    async def start(self, cmd: list[str] | None = None, *, mode: tuple[str, ...] | None = None) -> None:
        self.proc = await asyncio.create_subprocess_exec(
            *(cmd or self.cmd), cwd=self.project,
            stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE, stderr=sys.stderr,
            limit=64 * 1024 * 1024, start_new_session=True)
        self.fresh = True  # the first request also waits for the import (Mathlib, corpora)
        self.owed = 0
        self._mode = mode

    def warm(self, *, after_timeout: bool = False) -> None:
        """Start the process in the background and wait for its import, so that the next request
        does not pay for it: a cold start takes about 100 s with Mathlib, the corpora and the memo,
        longer than a client waits for one call (bnss23 friction 11, 13). Called when the MCP server
        starts and after a timeout stopped the process."""
        if not self.autowarm or (self.warming is not None and not self.warming.done()):
            return
        try:
            loop = asyncio.get_running_loop()
            self.warming = loop.create_task(self._warm())
            self._restart_started_at = loop.time() if after_timeout else None
        except RuntimeError:  # no event loop (tests that drive the module directly)
            self.warming = None
            self._restart_started_at = None

    async def _warm(self) -> None:
        try:
            await self._request({"op": "decl_brief", "names": ["Nat"]}, is_warm=True)
        except Exception:  # a failure shows up again on the next real request
            pass
        finally:
            self._restart_started_at = None

    async def stop(self) -> None:
        if self.proc and self.proc.returncode is None:
            # `lake env` runs the server as a child: kill the whole process group
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            await self.proc.wait()
        self.proc = None
        self._mode = None

    def is_busy(self, *, mathlib_only: bool = False) -> bool:
        """True when a request would block waiting on cold-start/restart or an active request."""
        return (
            (self.warming is not None and not self.warming.done())
            or self.lock.locked()
            or self.proc is None
            or self.proc.returncode is not None
            or self._stamp() != self.version
            or (self._mode is not None and not (mathlib_only and "Mathlib" in self._mode))
        )

    @staticmethod
    def _busy_error(waited: float, *, restarting: bool, elapsed: float | None = None) -> dict:
        if restarting:
            out: dict = {
                "ok": False, "busy": True, "restarting": True, "retryable": True,
            }
            if elapsed is not None:
                out["elapsed_s"] = round(elapsed, 1)
                out["error"] = (
                    f"the Lean server is still restarting in the background after an earlier timeout "
                    f"(elapsed {elapsed:.0f} s, typically ~2 min); retry shortly — "
                    "avoid sending parallel `check` calls while it warms"
                )
            else:
                out["error"] = (
                    f"the Lean server is still restarting in the background (waited {waited:.0f} s); "
                    "retry shortly — avoid sending parallel `check` calls while it warms"
                )
            return out
        return {
            "ok": False, "busy": True, "retryable": True,
            "error": f"the Lean server stayed busy with an earlier request (waited {waited:.0f} s); "
                     "retry shortly — avoid queuing multiple long `check` calls in parallel",
        }

    async def _wait_warming(self, loop: asyncio.AbstractEventLoop, started: float) -> dict | None:
        if self.warming is None or self.warming.done():
            return None
        budget = min(LOCK_TIMEOUT, RESTART_WAIT) if self._restart_started_at is not None else LOCK_TIMEOUT
        wait = max(0.0, budget - (loop.time() - started))
        try:
            await asyncio.wait_for(asyncio.shield(self.warming), wait)
        except asyncio.TimeoutError:
            elapsed = (loop.time() - self._restart_started_at) if self._restart_started_at is not None else None
            return self._busy_error(loop.time() - started, restarting=True, elapsed=elapsed)
        return None

    async def _cancel_warming(self) -> None:
        if self.warming is not None and not self.warming.done():
            self.warming.cancel()
            try:
                await self.warming
            except (asyncio.CancelledError, Exception):
                pass
        self.warming = None
        self._restart_started_at = None

    async def _acquire_lock(self, loop: asyncio.AbstractEventLoop, started: float, *, is_warm: bool) -> dict | None:
        try:
            if is_warm:
                await self.lock.acquire()
            else:
                wait = max(0.0, LOCK_TIMEOUT - (loop.time() - started))
                await asyncio.wait_for(self.lock.acquire(), wait)
            return None
        except asyncio.TimeoutError:
            restarting = self.warming is not None and not self.warming.done()
            elapsed = (loop.time() - self._restart_started_at) if (restarting and self._restart_started_at is not None) else None
            return self._busy_error(loop.time() - started, restarting=restarting, elapsed=elapsed)

    def _can_reuse_own_imports(self, mods: tuple[str, ...], clash_modules: tuple[str, ...]) -> bool:
        return (
            self._mode is not None
            and set(mods).issubset(self._mode)
            and not any(c in self._mode for c in clash_modules)
        )

    async def _send(self, req: dict, loop: asyncio.AbstractEventLoop, started: float,
                    *, is_warm: bool, warm_on_timeout: bool) -> dict:
        assert self.proc and self.proc.stdin and self.proc.stdout

        def req_limit() -> float:
            if is_warm:
                return WARM_TIMEOUT if self.fresh else TIMEOUT
            remaining = CALL_TIMEOUT - (loop.time() - started)
            base = (TIMEOUT + 180) if self.fresh else TIMEOUT
            return min(base, remaining)

        limit = req_limit()
        if limit <= 0:
            return self._busy_error(loop.time() - started, restarting=False)
        try:
            while self.owed:  # answers to cancelled requests
                if not await asyncio.wait_for(self.proc.stdout.readline(), limit):
                    break
                self.owed -= 1
        except asyncio.TimeoutError:
            await self.stop()
            if warm_on_timeout:
                self.warm(after_timeout=True)
            return {
                "ok": False, "timed_out": True, "retryable": True,
                "error": f"timeout: an earlier cancelled request kept the Lean server busy for more than "
                         f"{limit:.0f} s; the server is restarting in the background. Retry shortly.",
            }

        limit = req_limit()
        if limit <= 0:
            return self._busy_error(loop.time() - started, restarting=False)
        self.proc.stdin.write((json.dumps(req, ensure_ascii=False) + "\n").encode())
        await self.proc.stdin.drain()
        try:
            line = await asyncio.wait_for(self.proc.stdout.readline(), limit)
            self.fresh = False
        except asyncio.TimeoutError:
            await self.stop()
            if warm_on_timeout:
                self.warm(after_timeout=True)
            return {
                "ok": False, "timed_out": True,
                "error": f"timeout: the request took more than {limit:.0f} s and was "
                         "stopped; the server is restarting in the background (about 2 minutes). For `check` "
                         "of a long file, pass `only` (the declarations you changed) so that the other proofs "
                         "are not elaborated; avoid long `#eval` or `decide` computations.",
            }
        except asyncio.CancelledError:
            # the caller went away: the process still answers this request later
            if self.proc is not None and self.proc.returncode is None:
                self.owed += 1
            raise
        if not line:
            was_fresh = self.fresh
            self.proc = None
            self._mode = None
            return {
                "ok": False,
                "exit_early": was_fresh,
                "error": "the Lean server exited; it will be restarted on the next request",
            }
        return json.loads(line)

    async def request(self, req: dict) -> dict:
        return await self._request(req, is_warm=False)

    async def request_current(self, req: dict) -> dict:
        return await self._request(req, is_warm=False, use_current=True)

    async def request_mathlib(self, req: dict) -> dict:
        if self._mode is not None and "Mathlib" in self._mode:
            return await self.request_current(req)
        return await self.request(req)

    async def request_own_imports(self, req: dict, imports: list[str],
                                  clash_modules: tuple[str, ...] = ()) -> dict:
        """Elaborate a served module against a persistent lightweight `aquifer-serve` loaded with
        only its own imports, keeping a single Lean process alive and avoiding Mathlib reloads."""
        mods = tuple(sorted({m.strip() for m in imports if m and m.strip()})) or ("Init",)
        loop = asyncio.get_running_loop()
        started = loop.time()
        await self.refresh(warm=False)
        if self._mode is None:
            await self._cancel_warming()
        if (busy := await self._acquire_lock(loop, started, is_warm=False)) is not None:
            return busy
        try:
            if self.proc is None or self.proc.returncode is not None or not self._can_reuse_own_imports(mods, clash_modules):
                await self.stop()
                await self.start(self.own_imports_cmd(mods), mode=mods)
            return await self._send(req, loop, started, is_warm=False, warm_on_timeout=False)
        finally:
            self.lock.release()

    async def _request(self, req: dict, *, is_warm: bool, use_current: bool = False) -> dict:
        loop = asyncio.get_running_loop()
        started = loop.time()
        await self.refresh()

        if not is_warm and not use_current:
            if (busy := await self._wait_warming(loop, started)) is not None:
                return busy

        if (busy := await self._acquire_lock(loop, started, is_warm=is_warm)) is not None:
            return busy

        acquired = True
        try:
            if not is_warm and not use_current and self._mode is not None:
                # Leaving `own_imports` mode: drop its worker before starting full `aquifer-serve`
                # so at most one Mathlib process occupies memory at a time.
                await self.stop()
            # Delegate cold start to one background `_warm()` task when autowarm is enabled, so
            # queued callers neither steal the lock for a synchronous cold start nor kill an
            # in-progress import if their own wait budget expires.
            if not is_warm and self.autowarm and (self.proc is None or self.proc.returncode is not None):
                self.warm()
                self.lock.release()
                acquired = False
                if (busy := await self._wait_warming(loop, started)) is not None:
                    return busy
                if (busy := await self._acquire_lock(loop, started, is_warm=False)) is not None:
                    return busy
                acquired = True

            if self.proc is None or self.proc.returncode is not None:
                await self.start()
            return await self._send(req, loop, started, is_warm=is_warm, warm_on_timeout=not is_warm)
        finally:
            if acquired:
                self.lock.release()
