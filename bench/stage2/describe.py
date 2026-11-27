"""One-screen description of a benchmark run: the tool calls (with queries) and how it ended.

Usage: python3 -I describe.py <run.json> [...]

For quick monitoring while a round is running (no Lean process needed). The final verdict is
`verify.py`'s; here the last `check` result is shown as the run's own evidence.
"""
import json
import sys


def short(x, n):
    s = json.dumps(x, ensure_ascii=False) if not isinstance(x, str) else x
    s = s.replace("\n", " ")
    return s if len(s) <= n else s[:n] + "…"


for path in sys.argv[1:]:
    r = json.load(open(path))
    res = r["result"] if isinstance(r["result"], dict) else {}
    print(f"== {r['task']} [{r['condition']}] {r['wall_seconds']} s, {res.get('num_turns')} turns, "
          f"MCP {r.get('mcp_status')}")
    last_check = None
    for c in r.get("calls", []):
        name = c["name"].split("__")[-1]
        inp = dict(c.get("input") or {})
        if name == "check":
            cs = c.get("check") or {}
            last_check = (cs.get("passed"), cs.get("sorry"))
            print(f"  check: passed={cs.get('passed')}, errors={cs.get('errors')}, sorry={cs.get('sorry')}")
            continue
        print(f"  {name}: {short(inp, 160)}")
        ex = c.get("result_excerpt", "")
        hits = ex.count('\\"name\\"') or ex.count('"name"')
        print(f"     -> {'error ' if c.get('is_error') else ''}{hits} names in result; {short(ex, 160)}")
    text = (res.get("result") or "").strip().split("\n")[0]
    print(f"  answer: {short(text, 220)}")
    if last_check:
        print(f"  last check: passed={last_check[0]}, sorry={last_check[1]}")
