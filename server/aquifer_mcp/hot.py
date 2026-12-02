"""Use a changed server code without reconnecting the MCP client (dogfooding 2026-12-02: after every
fix to `aquifer_mcp/*.py` the user had to type `/mcp` to reconnect before the fix could be checked).

The running FastMCP server keeps its connection; its tool manager is replaced by `ToolProxy`. Before
each tool call the proxy compares the modification times of the package's `.py` files with those
of the loaded code. If they changed, the package's modules are imported afresh (new module objects,
so a failing import leaves the old code in place) and the new `main` is set up from the same
command-line arguments, keeping the Lean process (`LeanServer`) and the attempts store. The call is
then run by the new code. Only this file is not reloaded: a change to it still needs a reconnect.

The client keeps the tool descriptions and input schemas it was given at connection time, so when
those changed a result says so (`main.finish`); a change of behaviour needs nothing.
"""
import importlib
import os
import sys

PACKAGE = __name__.rpartition(".")[0]
DIR = os.path.dirname(os.path.abspath(__file__))
SELF = os.path.basename(__file__)


def code_stamp(exclude: str | None = SELF) -> tuple:
    """Modification times of the package's `.py` files (this file left out by default)."""
    return tuple(sorted((f, os.stat(os.path.join(DIR, f)).st_mtime_ns)
                        for f in os.listdir(DIR) if f.endswith(".py") and f != exclude))


def tool_signatures(module) -> dict:
    return {t.name: (t.description, repr(t.parameters)) for t in module.mcp._tool_manager.list_tools()}


class ToolProxy:
    """Stands in for the running server's tool manager and forwards to the current code's."""

    def __init__(self, module, args):
        self.module = module  # the current `main` module (initially `__main__`)
        self.manager = module.mcp._tool_manager  # its tool manager
        self.args = args  # its parsed command-line arguments
        self.stamp = code_stamp()
        self.reloads = 0
        self.error: str | None = None  # the last failed reload, reported until the code is fixed
        self.signatures = tool_signatures(module)
        self.tools_changed = False  # the client's descriptions and schemas are out of date
        self.retired = []  # Lean processes of replaced `LeanServer`s, stopped before the next call

    def reload(self) -> None:
        stamp = code_stamp()
        if stamp == self.stamp:
            return
        package = sys.modules[PACKAGE]
        old = {k: v for k, v in sys.modules.items()
               if k.startswith(PACKAGE + ".") and k != __name__}
        for k in old:
            del sys.modules[k]
            # `from . import memo` takes the package's attribute, not `sys.modules`
            package.__dict__.pop(k.rpartition(".")[2], None)
        # a changed `lean.py` needs a new `LeanServer`; otherwise the running process is kept
        new_lean = dict(stamp).get("lean.py") != dict(self.stamp).get("lean.py")
        try:
            module = importlib.import_module(PACKAGE + ".main")
            module.setup(self.args, keep=None if new_lean else self.module)
        except Exception as exc:  # keep serving with the old code, and say why
            for k in [k for k in sys.modules if k.startswith(PACKAGE + ".") and k != __name__]:
                del sys.modules[k]
            sys.modules.update(old)
            for k, v in old.items():
                setattr(package, k.rpartition(".")[2], v)
            self.stamp = stamp
            self.error = f"{type(exc).__name__}: {exc}"
            return
        if new_lean:
            self.retired.append(self.module.lean)
        self.module, self.manager, self.stamp, self.error = module, module.mcp._tool_manager, stamp, None
        self.reloads += 1
        self.tools_changed |= tool_signatures(module) != self.signatures

    def _current(self):
        return self.manager

    def list_tools(self):
        return self._current().list_tools()

    def get_tool(self, name):
        return self._current().get_tool(name)

    async def call_tool(self, name, arguments, context=None, convert_result=False):
        self.reload()
        while self.retired:
            await self.retired.pop().stop()
        return await self._current().call_tool(name, arguments, context=context, convert_result=convert_result)

    def __getattr__(self, name):
        return getattr(self._current(), name)


PROXY: ToolProxy | None = None  # the running server's proxy (None in tests and benchmarks)
STARTED = code_stamp(exclude=None)


def install(module, args) -> ToolProxy:
    """Replace the tool manager of `module.mcp` (the server about to run) by a `ToolProxy`."""
    global PROXY
    PROXY = ToolProxy(module, args)
    module.mcp._tool_manager = PROXY
    return PROXY


def notes() -> dict:
    """What a tool result should say about the server's code: a reload that failed, tool
    descriptions the client has not seen, or a change that only a reconnect picks up."""
    out = {}
    if PROXY is None:
        if code_stamp(exclude=None) != STARTED:
            out["server_stale"] = ("the Aquifer MCP server's code changed after it started; reconnect "
                                   "it (e.g. /mcp in Claude Code) to use the new version")
        return out
    if dict(code_stamp(exclude=None)).get(SELF) != dict(STARTED).get(SELF):
        out["server_stale"] = (f"{SELF} (the code reloader) changed after the server started; reconnect "
                               "it (e.g. /mcp in Claude Code) to use the new version")
    if PROXY.error:
        out["server_reload_error"] = (f"the changed server code failed to load ({PROXY.error}); this "
                                      "result comes from the previous code")
    if PROXY.tools_changed:
        out["server_tools_changed"] = ("tool descriptions or parameters changed after connecting; the "
                                       "new code is in use, reconnect (/mcp) to see the new descriptions")
    return out
