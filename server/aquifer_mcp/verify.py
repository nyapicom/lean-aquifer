"""Compile a final file using its own imports, then audit the compiled target theorem.

This runs ordinary Lean and imports its output in a separate process. It is not an OS sandbox
or an independent implementation of the Lean kernel. Only use trusted/cooperative source here.
"""
import asyncio
import json
import os
import signal
import tempfile
import uuid
from pathlib import Path


async def _run(cmd: list[str], project: str, env: dict[str, str], timeout: float,
               stdin: str | None = None) -> tuple[int, str, str]:
    proc = await asyncio.create_subprocess_exec(
        *cmd, cwd=project, env=env, start_new_session=True,
        stdin=asyncio.subprocess.PIPE if stdin is not None else asyncio.subprocess.DEVNULL,
        stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
    try:
        out, err = await asyncio.wait_for(proc.communicate(
            stdin.encode() if stdin is not None else None), timeout)
        return proc.returncode, out.decode(errors="replace"), err.decode(errors="replace")
    finally:
        # Also stop children left behind by Lean, on success, cancellation or timeout.
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        await proc.wait()


# Bounded below MCP's 3-minute client timeout so `verify` terminates Lean cleanly and returns a
# structured timeout error instead of hanging the MCP client (dogfood/log/2026-12-17-erdos91-eight.md).
VERIFY_TIMEOUT = float(os.environ.get("AQUIFER_VERIFY_TIMEOUT", "150"))


async def verify_file(project: str, serve_bin: str, source: str, declaration: str = "task",
                      forbidden: list[str] | None = None, timeout: float | None = None) -> dict:
    """The timeout is one total wall-clock budget for compilation and auditing."""
    if timeout is None:
        timeout = VERIFY_TIMEOUT
    phase = "compile"
    with tempfile.TemporaryDirectory(prefix="aquifer-verify-") as directory:
        module = "AquiferVerify" + uuid.uuid4().hex
        path = Path(directory) / (module + ".lean")
        audit_path = Path(directory) / "audit.json"
        path.write_text(source, encoding="utf-8")
        request = json.dumps({"name": declaration, "forbidden": forbidden or []}) + "\n"
        try:
            rc, out, err = await _run(
                ["lake", "env", os.path.abspath(serve_bin), "--verify",
                 str(path), module, str(audit_path)],
                project, dict(os.environ), timeout, request)
            if not audit_path.exists():
                # as messages, so that `verify` explains them like `check` (`differs`, `note_…`):
                # a raw diagnostic sent the proof back to `check` (Erdős 80, Finish)
                messages = [m for m in json_messages(out) if m["severity"] == "error"]
                r = {"ok": True, "passed": False, "compiled": False, "phase": phase}
                if messages:
                    r["messages"] = messages
                else:
                    r["diagnostics"] = (out + err)[-12000:]
                return r
            phase = "audit"
            if rc:
                return {"ok": False, "passed": False, "compiled": True, "phase": phase,
                        "error": "compiled-declaration audit failed", "diagnostics": (out + err)[-12000:]}
            try:
                result = json.loads(audit_path.read_text(encoding="utf-8"))
                if not isinstance(result, dict):
                    raise ValueError("expected an audit object")
            except (OSError, json.JSONDecodeError, ValueError):
                return {"ok": False, "passed": False, "compiled": True, "phase": phase,
                        "error": "invalid audit response", "diagnostics": (out + err)[-12000:]}
            result["compiled"] = True
            result["verification"] = "compiled_file"
            result["passed"] = bool(result.get("ok") and result.get("passed"))
            return result
        except asyncio.TimeoutError:
            if audit_path.exists():
                phase = "audit"
            return {"ok": False, "passed": False, "compiled": phase == "audit", "phase": phase,
                    "timed_out": True,
                    "error": f"verification timed out after {timeout:g} seconds (phase: {phase}); "
                             "split heavy proofs or move reusable lemmas to memo modules, or raise "
                             "AQUIFER_VERIFY_TIMEOUT"}



def json_messages(out: str) -> list[dict]:
    """Lean's `--json` output as `{line, column, severity, text}`."""
    messages = []
    for line in out.splitlines():
        try:
            m = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(m, dict) and "severity" in m:
            pos = m.get("pos") or {}
            messages.append({"line": pos.get("line"), "column": pos.get("column"),
                             "severity": m["severity"], "text": m.get("data", "")})
    return messages


async def compile_messages(project: str, source: str, timeout: float = 300) -> dict:
    """Compile a file with its own imports in a fresh process (no audit) and return Lean's
    messages as `{line, column, severity, text}` (`lean --json`)."""
    with tempfile.TemporaryDirectory(prefix="aquifer-compile-") as directory:
        path = Path(directory) / ("AquiferCheck" + uuid.uuid4().hex + ".lean")
        path.write_text(source, encoding="utf-8")
        try:
            rc, out, err = await _run(["lake", "env", "lean", "--json", str(path)], project,
                                      dict(os.environ), timeout)
        except asyncio.TimeoutError:
            return {"ok": False, "passed": False, "error": f"compilation timed out after {timeout:g} seconds"}
        messages = json_messages(out)
        errors = any(m["severity"] == "error" for m in messages)
        r = {"ok": True, "passed": rc == 0 and not errors, "messages": messages}
        if rc and not errors:
            r["diagnostics"] = (out + err)[-4000:]
        return r
