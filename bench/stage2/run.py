"""Stage 2 measurement (docs/spec.md §10, ADR 0011): solve proof tasks with and without Aquifer.

Usage:
  python3 -I run.py <tasks.jsonl> <out-dir> --conditions base,aquifer --runs 1 [--only TASK,...]
         [--model sonnet] [--max-turns 40] [--timeout 1200]

Each run is one non-interactive Claude Code session (`claude -p`) in an empty directory, with no
built-in tools (no file access, shell or web) and one MCP server:
  base     — Aquifer's `check` only, against Mathlib only (no corpus loaded or importable)
  aquifer  — all Aquifer tools, with the served corpora (Compfiles, formal-conjectures) loaded;
             their modules may be imported
The prompt is the same in both conditions. Results go to <out-dir>/<task>.<condition>.<run>.json
(the `claude` JSON result plus the extracted final file). `verify.py` checks them afterwards.

Environment: AQUIFER_ROOT (repository root; default: two levels up from this file).
"""
from __future__ import annotations

import argparse
import json
import os
import re
import signal
import threading
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tools"))
from public_logs import public_run

ROOT = os.environ.get("AQUIFER_ROOT", os.path.abspath(os.path.join(os.path.dirname(__file__), "../..")))
WORK = os.path.join(ROOT, "ingest/work")
SERVE_BIN = os.path.join(ROOT, "lean/.lake/build/bin/aquifer-serve")

PROMPT = """Prove the following theorem in Lean 4 with Mathlib (Lean v4.36.0, the Mathlib version of \
the `check` tool).

```lean
{header}
theorem task : {statement} := by
  sorry
```

Use the tools you have. Verify your proof with the `check` tool before answering. Do not change \
the statement. You may add imports of modules that `check` accepts.

End your answer with the complete Lean file in one ```lean code block. If you could not find a \
proof, end with your best attempt in the same form."""


# Conditions of ADR 0014 evaluation 2 (natural-language search on or off, everything else current)
CURRENT = ("current", "current_nl", "current_nl_strong")
NL_CONDITIONS = ("current_nl", "current_nl_strong")
# ADR 0014 evaluation 3, condition C: the task prompt itself asks for searching
STRONG = """

Before proving each lemma or intermediate step yourself, check whether a stored result already \
gives it: use `search` with `query` (a plain-English description of what you need) or with \
`goal`, and read the suggestions that failed `check` calls return."""
# AI-written statement summaries for the natural-language search (ADR 0014)
NL_SUMMARIES = [os.path.join(WORK, "serve/nl-summaries-compfiles.ndjson"),
                os.path.join(WORK, "serve/nl-descriptions-compfiles.ndjson")]


def mcp_config(condition: str, exclude_file: str | None = None, deny_sources: list[str] | None = None) -> dict:
    corpus = os.path.join(WORK, "serve")
    if condition == "base":
        modules, corpora = "Mathlib", []
    else:
        modules = "Mathlib,AquiferServed"
        corpora = ["--corpus", "compfiles", f"{corpus}/compfiles-keys.ndjson",
                   f"{WORK}/exports/compfiles/sources.ndjson", f"{WORK}/compfiles",
                   "--corpus", "formal-conjectures", f"{corpus}/fc-keys.ndjson",
                   f"{WORK}/exports/fc/sources.ndjson", f"{WORK}/served",
                   "--local", f"{corpus}/served-local.ndjson"]
        if exclude_file:  # T1: the task's own theorem is hidden from the index (ADR 0011 §2)
            corpora += ["--exclude", exclude_file]
        for sid in deny_sources or []:  # T1: the task's own source cannot be looked up
            corpora += ["--deny-source", sid]
    if condition in CURRENT:  # evaluation 2 of ADR 0014: the current tools, with or without `query`
        env = {"AQUIFER_MCP_INSTRUCTIONS": "on", "AQUIFER_CHECK_SUGGESTIONS": "on",
               "AQUIFER_LEXICAL_SEARCH": "on", "AQUIFER_NL_SEARCH": "on" if condition in NL_CONDITIONS else "off",
               "AQUIFER_MCP_TOOLS": "resolve,search,get,expand,check,verify"}
    return {"mcpServers": {"aquifer": {
        # the condition without Aquifer gets only `check` and not the usage instructions (ADR 0011)
        "env": env if condition in CURRENT else {"AQUIFER_MCP_INSTRUCTIONS": "off" if condition == "base" else "legacy",
                # Preserve the original treatment; automatic suggestions need a separate arm.
                "AQUIFER_CHECK_SUGGESTIONS": "off",
                "AQUIFER_LEXICAL_SEARCH": "off",
                "AQUIFER_NL_SEARCH": "off",
                "AQUIFER_MCP_TOOLS": "check" if condition == "base" else
                "resolve,search,get,expand,check,attempt_record,attempt_list"},
        "command": "uv",
        "args": ["run", "--directory", os.path.join(ROOT, "server"), "python", "-m", "aquifer_mcp.main",
                 "--project", f"{WORK}/served", "--serve-bin", SERVE_BIN, "--modules", modules,
                 *corpora, *[x for f in NL_SUMMARIES if condition in NL_CONDITIONS and os.path.exists(f)
                             for x in ("--nl-summaries", f)],
                 "--attempts", os.path.join(tempfile.gettempdir(), "aquifer-bench-attempts.sqlite")]}}}


def tools(condition: str) -> list[str]:
    if condition == "base":
        return ["mcp__aquifer__check"]
    if condition in CURRENT:
        return ["mcp__aquifer__" + t for t in ("check", "resolve", "search", "get", "expand", "verify")]
    return ["mcp__aquifer__check", "mcp__aquifer__resolve", "mcp__aquifer__search",
            "mcp__aquifer__get", "mcp__aquifer__expand"]


def check_summary(text: str) -> dict:
    """Pass/fail of a `check` call, from its (MCP-wrapped) JSON result."""
    try:
        body = json.loads(text)
        if isinstance(body, list):  # MCP content blocks
            body = json.loads(body[0]["text"])
        return {"passed": body.get("passed"), "error": body.get("error"),
                "errors": sum(m.get("severity") == "error" for m in body.get("messages", [])),
                "sorry": any("sorryAx" in d.get("axioms", []) for d in body.get("decls", [])),
                # what the check put in front of the solver (ADR 0012 / 0014)
                "suggested": [c.get("name") for s in body.get("suggestions", []) for c in s.get("candidates", [])],
                "related_by_meaning": [x.get("name") for s in body.get("related_by_meaning", [])
                                       for x in s.get("results", [])]}
    except (json.JSONDecodeError, KeyError, IndexError, TypeError):
        return {"unparsed": True}


def final_lean(text: str) -> str | None:
    blocks = re.findall(r"```lean\s*\n(.*?)```", text or "", re.S)
    return blocks[-1] if blocks else None


def run_one(task: dict, condition: str, model: str, max_turns: int, timeout: int,
            *, config: dict | None = None, allowed_tools: list[str] | None = None,
            prompt_override: str | None = None) -> dict:
    header = "import Mathlib\n\nopen " + " ".join(task["opens"]) if task.get("opens") else "import Mathlib"
    prompt = PROMPT.format(header=header, statement=task["statement"])
    if condition == "current_nl_strong":
        prompt += STRONG
    if task.get("context"):
        prompt = task["context"] + "\n\n" + prompt
    if prompt_override is not None:
        prompt = prompt_override
    with tempfile.TemporaryDirectory(prefix="aquifer-bench-") as d:
        cfg = os.path.join(d, ".mcp-bench.json")
        exclude = None
        if task.get("hidden"):
            exclude = os.path.join(d, ".hidden.txt")
            open(exclude, "w").write("\n".join(task["hidden"]) + "\n")
        with open(cfg, "w") as config_file:
            json.dump(config if config is not None else mcp_config(condition, exclude, task.get("deny_sources")), config_file)
        cmd = ["claude", "-p", prompt, "--output-format", "stream-json", "--verbose", "--model", model,
               "--max-turns", str(max_turns), "--tools", "", "--strict-mcp-config", "--mcp-config", cfg,
               "--allowedTools", *(tools(condition) if allowed_tools is None else allowed_tools), "--no-session-persistence"]
        t0 = time.time()
        # Own process group: when the session ends (or times out), every child it left behind
        # (MCP server, Lean) is killed, so that it cannot hold our pipes open.
        p = subprocess.Popen(cmd, cwd=d, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                             start_new_session=True)
        bufs = {"out": [], "err": []}
        readers = [threading.Thread(target=lambda f, k: bufs[k].extend(iter(f.readline, "")), args=(f, k),
                                    daemon=True) for f, k in ((p.stdout, "out"), (p.stderr, "err"))]
        for th in readers:
            th.start()
        try:
            rc = p.wait(timeout=timeout)  # the session itself, not its pipes
        except subprocess.TimeoutExpired:
            rc = -1
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        for th in readers:
            th.join(timeout=10)
        out, err = "".join(bufs["out"]), "".join(bufs["err"]) + ("\ntimeout" if rc == -1 else "")
        wall = time.time() - t0
    # stream-json: the init event says whether the MCP server connected; the result event is the
    # same object as `--output-format json`; assistant events carry the tool calls.
    res, mcp_status, tool_calls, calls = {}, None, {}, []
    for line in out.splitlines():
        try:
            ev = json.loads(line)
        except json.JSONDecodeError:
            continue
        if ev.get("type") == "system" and ev.get("subtype") == "init":
            mcp_status = {m.get("name"): m.get("status") for m in ev.get("mcp_servers", [])}
        elif ev.get("type") == "assistant":
            for b in ev.get("message", {}).get("content", []):
                if b.get("type") == "tool_use":
                    tool_calls[b["name"]] = tool_calls.get(b["name"], 0) + 1
                    calls.append({"id": b.get("id"), "name": b["name"], "input": b.get("input")})
        elif ev.get("type") == "user":
            # tool results: keep a short excerpt and whether the call was refused or failed
            for b in ev.get("message", {}).get("content", []) if isinstance(ev.get("message", {}).get("content"), list) else []:
                if b.get("type") == "tool_result":
                    for c in calls:
                        if c["id"] == b.get("tool_use_id"):
                            body = b.get("content")
                            text = body if isinstance(body, str) else json.dumps(body, ensure_ascii=False)
                            c["is_error"] = bool(b.get("is_error"))
                            c["result_excerpt"] = text[:1500]
                            if c["name"].endswith("__check"):
                                c["check"] = check_summary(text)
        elif ev.get("type") == "result":
            res = ev
    return public_run({"task": task["task"], "condition": condition, "model": model, "returncode": rc,
            "wall_seconds": round(wall, 1),
            # the session's own time (wall time also includes starting and stopping processes)
            "session_seconds": round(res.get("duration_ms", 0) / 1000, 1) if isinstance(res, dict) else None,
            "stderr": (err or "")[-2000:], "mcp_status": mcp_status,
            "tool_calls": tool_calls, "calls": calls, "result": res,
            "final_file": final_lean(res.get("result", "") if isinstance(res, dict) else "")})


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("tasks")
    ap.add_argument("out")
    ap.add_argument("--conditions", default="base,aquifer")
    ap.add_argument("--runs", type=int, default=1)
    ap.add_argument("--only", default="")
    ap.add_argument("--model", default="sonnet")
    ap.add_argument("--max-turns", type=int, default=40)
    ap.add_argument("--timeout", type=int, default=1200)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    tasks = [json.loads(l) for l in open(a.tasks)]
    if a.only:
        keep = set(a.only.split(","))
        tasks = [t for t in tasks if t["task"] in keep]
    for r in range(a.runs):
        for t in tasks:
            for c in a.conditions.split(","):
                path = os.path.join(a.out, f"{t['task']}.{c}.{r}.json")
                if os.path.exists(path):
                    continue
                rec = run_one(t, c, a.model, a.max_turns, a.timeout)
                res = rec["result"] if isinstance(rec["result"], dict) else {}
                text = str(res.get("result", "")) + rec["stderr"]
                if (res.get("is_error") or rec["returncode"] not in (0, -1)) and \
                        re.search(r"usage limit|rate limit|limit reached|resets at|hit your .*limit", text, re.I):
                    # not a result: stop here, rerunning later resumes from this run
                    print(f"usage limit reached at {t['task']} {c} run{r}: {text[-300:]}", flush=True)
                    return
                if (rec["mcp_status"] or {}).get("aquifer") != "connected":
                    # the tools were not there: not a valid run of either condition (ADR 0011)
                    print(f"MCP server not connected at {t['task']} {c} run{r}: {rec['mcp_status']} "
                          f"{rec['stderr'][-300:]}", flush=True)
                    return
                json.dump(rec, open(path, "w"), ensure_ascii=False, indent=1)
                res = rec["result"] if isinstance(rec["result"], dict) else {}
                print(f"{t['task']} {c} run{r}: {rec['session_seconds']}s (wall {rec['wall_seconds']}s), turns={res.get('num_turns')}, "
                      f"tools={rec['tool_calls']}, final_file={'yes' if rec['final_file'] else 'no'}", flush=True)


if __name__ == "__main__":
    main()
