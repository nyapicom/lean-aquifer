"""The call log: one JSON line per tool call (time, process, tool, kind of search, file).

The `## 数字` block of a dogfood log counted `check` and the searches by hand, so a stretch of
work done by another agent (Codex) came out as `?` (retro 8, 2026-12-11: Erdős 61 c5 and 65).
The server writes every call here instead, and `docs/retro/metrics.py` fills a `?` from the calls
around the problem's work file. The log is local data (not committed); `AQUIFER_CALL_LOG=off`
turns it off.
"""
import datetime
import json
import os

SEARCH_KINDS = ("goal", "query", "name", "module", "source")


def entry(tool: str, arguments: dict) -> dict:
    e = {"ts": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
         "pid": os.getpid(), "tool": tool}
    if tool == "search":
        e["kind"] = next((k for k in SEARCH_KINDS if arguments.get(k)), None)
    f = arguments.get("file")
    if isinstance(f, str) and "\n" not in f and f.strip().endswith(".lean"):
        e["file"] = os.path.abspath(os.path.expanduser(f.strip()))
    return e


def install(manager, path: str | None) -> None:
    """Log each call of `manager` (a FastMCP tool manager) to `path` before running it."""
    if not path or getattr(manager, "_aquifer_call_log", None) == path:
        return
    original = manager.call_tool

    async def call_tool(name, arguments, *args, **kwargs):
        try:
            with open(path, "a", encoding="utf-8") as out:
                out.write(json.dumps(entry(name, arguments or {}), ensure_ascii=False) + "\n")
        except OSError:
            pass  # a log that cannot be written must not fail the call
        return await original(name, arguments, *args, **kwargs)

    manager.call_tool = call_tool
    manager._aquifer_call_log = path
