"""Numbers for the retrospective (docs/retro/README.md). Read-only; prints to stdout.

Usage: python3 docs/retro/metrics.py [--sessions N]

Repo part: size of always-read files, current-rule documents, custom agents, ADR count, open fix
candidates, logs since the last retro.
Problem part: the `## 数字` block of each dogfood log (ADR 0025) as one row per problem; a `?` for
`check`, `verify` or a search count is filled (marked `*`) from the server's call log
`dogfood/calls.ndjson` (the calls around the log's work file).
Claude / Antigravity CLI parts (when the local transcript directories are readable): per session
(parent + all subagents, ADR 0032), turns, parent max context, total equivalent input tokens
(`eff = in + 1.25*cc + 0.1*cr + 5*out`), subagent share, output tokens, model mix, tool
parallelism (1-tool/turn ratio), cache recreation spikes (Claude), and non-image tool-result
breakdown. Codex sessions are not covered.
"""

from __future__ import annotations

import argparse
import datetime
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ALWAYS_READ = ["CLAUDE.md", "AGENTS.md"]
PLAN_LIMIT = 8000
NUMBER_KEYS = ["check", "verify", "search_query", "search_name", "search_source", "grep_outside", "papers",
               "memo_added", "memo_reused", "prior_art", "clears", "friction", "friction_cost", "fixed_now"]
CALLS = ROOT / "dogfood/calls.ndjson"
WORK_FILE = re.compile(r"dogfood/([A-Z]\w*\.lean)")
# calls before a problem's first `check` of its work file count for it (its Plan) when they are
# this close to it and no other file was checked in between
PLAN_WINDOW = datetime.timedelta(hours=2)
CURRENT_RULES = ["docs/development-plan.md", "dogfood/README.md", "dogfood/PUBLISH.md",
                 "skills/aquifer-prove/SKILL.md", "docs/retro/README.md", "docs/spec.md"]


def size(rel: str) -> int:
    p = ROOT / rel
    return p.stat().st_size if p.exists() else 0


def last_retro_file() -> Path | None:
    # 2026-12-02.md, then 2026-12-02-2.md (a plain name sort puts "-2" first)
    retros = sorted((ROOT / "docs/retro").glob("20*.md"),
                    key=lambda p: (p.stem[:10], int(p.stem[11:] or 1)))
    return retros[-1] if retros else None


def repo_part() -> None:
    print("## repo")
    total = sum(size(f) for f in ALWAYS_READ)
    print(f"always read every session: {total} bytes ({', '.join(f'{f} {size(f)}' for f in ALWAYS_READ)})")
    for f in CURRENT_RULES:
        if (ROOT / f).exists():
            print(f"current rules: {f} {size(f)} bytes")
    agents_dir = ROOT / ".claude/agents"
    if agents_dir.is_dir():
        agents = sorted(agents_dir.glob("*.md"))
        asz = sum(a.stat().st_size for a in agents)
        print(f"custom agents (.claude/agents): {len(agents)} files, {asz} bytes")
    adrs = sorted((ROOT / "docs/decisions").glob("[0-9][0-9][0-9][0-9]-*.md"))
    addenda = sum(len(re.findall(r"^## 追記", a.read_text(), re.M)) for a in adrs)
    print(f"ADRs: {len(adrs)} (sections titled 追記: {addenda})")
    plan = (ROOT / "docs/development-plan.md").read_text()
    m_cands = re.search(r"^### 改修候補[^\n]*\n(.*?)(?=^#{2,3} |\Z)", plan, re.M | re.S)
    cands_body = m_cands.group(1) if m_cands else plan
    open_cands = [l for l in cands_body.splitlines() if re.match(r"\s*(?:-|\d+\.) ", l) and re.search(r"`\[[0-9]+\|[0-9]", l)]
    print(f"open fix candidates in the plan: {len(open_cands)}")
    if size("docs/development-plan.md") > PLAN_LIMIT:
        print(f"WARNING: the development plan is over {PLAN_LIMIT} bytes; move what is done to the logs (ADR 0025)")
    last_retro = last_retro_file()
    last_mtime = last_retro.stat().st_mtime if last_retro else 0
    logs = [p for p in (ROOT / "dogfood/log").glob("20*.md") if p.stat().st_mtime > last_mtime]
    print(f"last retro: {last_retro.name if last_retro else '-'}; dogfood logs changed since: {len(logs)}")
    catches = ROOT / "docs/retro/catches.md"
    if catches.exists():
        rows = [l for l in catches.read_text().splitlines() if re.match(r"\| 20\d\d-", l)]
        print(f"user catches: {len(rows)} total, {len(rows) - catches_at(last_retro) if last_retro else len(rows)}"
              " added since the last retro was committed")


# features of the core (ADR 0024) and work done outside Aquifer, as they appear in session logs
TOOL_PATTERNS = {
    "search(goal=)": r"search\(goal", "resolve": r"`resolve`|resolve\(", "expand": r"`expand`|expand\(",
    "search(query=)": r"search\(query", "search(name=)": r"search\(name", "search(source=)": r"search\(source",
    "check": r"`check`|check\(", "did_you_mean": r"did_you_mean", "related_by_meaning": r"related_by_meaning",
    "attempt_*": r"attempt_(record|list)", "grep (outside)": r"grep", "papers (outside)": r"論文|render_pdf",
    "external proofs (outside)": r"gh search|公開の (Lean の )?証明",
}


def tool_counts() -> None:
    """In how many problem logs each feature appears (retro layer 1, design premises; ADR 0024)."""
    logs = [p for p in (ROOT / "dogfood/log").glob("20*.md")
            if not re.search(r"backlog|memo-sync|publish|fix-cycles", p.name)]
    print(f"## tool appearances in {len(logs)} problem logs")
    for k, pat in TOOL_PATTERNS.items():
        n = sum(1 for p in logs if re.search(pat, p.read_text()))
        print(f"{k}: {n}")


def load_calls() -> list[dict]:
    if not CALLS.exists():
        return []
    out = []
    for line in CALLS.open(encoding="utf-8"):
        try:
            r = json.loads(line)
            r["at"] = datetime.datetime.fromisoformat(r["ts"])
            out.append(r)
        except (ValueError, KeyError):
            continue
    return out


def counted_calls(text: str, calls: list[dict]) -> dict[str, int] | None:
    """Counts of the calls for the log's work file (the `dogfood/*.lean` it names most): in each
    server process, from the first to the last call on that file, and the calls just before
    (`PLAN_WINDOW`) back to a call on another file. None when the log has no calls."""
    names = Counter(WORK_FILE.findall(text))
    if not names or not calls:
        return None
    work = "/dogfood/" + names.most_common(1)[0][0]
    picked: list[dict] = []
    for pid in {r.get("pid") for r in calls}:
        rows = sorted((r for r in calls if r.get("pid") == pid), key=lambda r: r["at"])
        touch = [i for i, r in enumerate(rows) if (r.get("file") or "").endswith(work)]
        if not touch:
            continue
        start = touch[0]
        while start > 0 and not rows[start - 1].get("file") and \
                rows[touch[0]]["at"] - rows[start - 1]["at"] <= PLAN_WINDOW:
            start -= 1
        picked += rows[start:touch[-1] + 1]
    if not picked:
        return None
    kinds = Counter((r["tool"], r.get("kind")) for r in picked)
    tools = Counter(r["tool"] for r in picked)
    return {"check": tools["check"], "verify": tools["verify"], "search_query": kinds[("search", "query")],
            "search_name": kinds[("search", "name")] + kinds[("search", "module")],
            "search_source": kinds[("search", "source")]}


def work_file(log: Path, text: str) -> Path | None:
    """The log's work file: the `dogfood/*.lean` it names most, else the one file for its Erdős
    number (older logs name it only by its theorem), else the one sharing most letters with the log."""
    names = Counter(n for n in re.findall(r"(?:dogfood/)?\b([A-Z]\w*\.lean)", text)
                    if (ROOT / "dogfood" / n).exists())
    num = re.match(r"\d{4}-\d\d-\d\d-erdos(\d+)-", log.name)
    same = sorted((ROOT / "dogfood").glob(f"Erdos{num.group(1)}[A-Z]*.lean")) if num else []
    named = [ROOT / "dogfood" / n for n, _ in names.most_common()]
    for f in named:
        if not same or f in same:
            return f
    if not same:
        return None
    stem = log.stem.split("-", 3)[-1].replace("-", "").lower()
    return max(same, key=lambda f: len(set(f.stem.lower()[5:]) & set(stem)))


def peak_lines(f: Path) -> int:
    """Largest line count the file had in any commit: memo moves shrink the final file."""
    out = subprocess.run(["git", "-C", str(ROOT), "log", "--reverse", "--numstat", "--format=",
                          "--", str(f.relative_to(ROOT))], capture_output=True, text=True).stdout
    n = peak = 0
    for line in out.splitlines():
        parts = line.split("\t")
        if len(parts) == 3 and parts[0].isdigit() and parts[1].isdigit():
            n += int(parts[0]) - int(parts[1])
            peak = max(peak, n)
    return max(peak, len(f.read_text().splitlines()))


def problem_table() -> None:
    """One row per dogfood log that has a `## 数字` block (ADR 0025), oldest first."""
    rows = []
    calls = load_calls()
    filled = False
    for p in sorted((ROOT / "dogfood/log").glob("20*.md")):
        text = p.read_text()
        m = re.search(r"^## 数字\n(.*?)(?=^## |\Z)", text, re.M | re.S)
        if not m:
            continue
        kv = dict(re.findall(r"^([a-z_]+):\s*(\S+)", m.group(1), re.M))
        if any(v == "?" for v in kv.values()):
            counts = counted_calls(text, calls) or {}
            for k, n in counts.items():
                if kv.get(k) == "?":
                    kv[k] = f"{n}*"
                    filled = True
        work = work_file(p, text)
        if work:
            # size of the proof: per-problem counts are compared per 100 lines (ADR 0030)
            lines = peak_lines(work)
            kv["lines"] = str(lines)
            for k, out in (("check", "chk100"), ("friction_cost", "cost100")):
                v = kv.get(k, "?").rstrip("*")
                if v.isdigit() and lines:
                    kv[out] = f"{100 * int(v) / lines:.1f}"
        rows.append((p.stem[:26], kv))
    print(f"## problems with a 数字 block: {len(rows)}")
    if not rows:
        return
    short = {"search_query": "sq", "search_name": "sn", "search_source": "ss", "grep_outside": "grep",
             "memo_added": "m+", "memo_reused": "mre", "prior_art": "prior", "friction": "fr",
             "friction_cost": "cost", "fixed_now": "fix"}
    keys = NUMBER_KEYS + ["lines", "chk100", "cost100"]
    print(f"{'log':26} " + " ".join(f"{short.get(k, k):>6}" for k in keys))
    for name, kv in rows:
        print(f"{name:26} " + " ".join(f"{kv.get(k, '-')[:6]:>6}" for k in keys))
    if filled:
        print("(* counted from dogfood/calls.ndjson, the server's call log)")


def catches_at(retro: Path) -> int:
    """Rows of catches.md in the commit that last touched the retro file (0 if uncommitted)."""
    def git(*args: str) -> str:
        return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True).stdout
    rev = git("log", "-1", "--format=%H", "--", str(retro.relative_to(ROOT))).strip()
    if not rev:
        return 0
    text = git("show", f"{rev}:docs/retro/catches.md")
    return len([l for l in text.splitlines() if re.match(r"\| 20\d\d-", l)])


def parse_jsonl_metrics(f: Path) -> dict:
    """Collect token, model, tool-result (text vs image), parallelism and cache-spike metrics."""
    seen: set[str] = set()
    names: dict[str, str] = {}
    chars: dict[str, list[int]] = {}
    models: Counter[str] = Counter()
    turns = inp = cc = cr = out = peak = spikes = spike_cc = 0
    tool_turns = serial_turns = images = 0
    for line in f.open(errors="replace"):
        try:
            m = json.loads(line).get("message")
        except json.JSONDecodeError:
            continue
        if not isinstance(m, dict):
            continue
        content = m.get("content")
        role = m.get("role")
        if isinstance(content, list):
            if role == "assistant":
                tcnt = sum(1 for b in content if isinstance(b, dict) and b.get("type") == "tool_use")
                if tcnt:
                    tool_turns += 1
                    if tcnt == 1:
                        serial_turns += 1
            for b in content:
                if not isinstance(b, dict):
                    continue
                if b.get("type") == "tool_use":
                    n = b.get("name", "?")
                    if n == "Bash" and (b.get("input") or {}).get("command"):
                        n = "Bash:" + b["input"]["command"].split()[0][:12]
                    elif n.startswith("mcp__aquifer__"):
                        n = "aq:" + n[len("mcp__aquifer__"):]
                    names[b["id"]] = n
                elif b.get("type") == "tool_result":
                    c = b.get("content")
                    k = names.get(b.get("tool_use_id"), "?")
                    is_img = isinstance(c, list) and any(
                        isinstance(x, dict) and x.get("type") == "image" for x in c)
                    if is_img:
                        images += 1
                        continue
                    clen = len(c) if isinstance(c, str) else len(json.dumps(c, ensure_ascii=False))
                    v = chars.setdefault(k, [0, 0])
                    v[0] += clen
                    v[1] += 1
        u = m.get("usage")
        mid = m.get("id")
        if u and (not mid or mid not in seen):
            if mid:
                seen.add(mid)
            turns += 1
            i_t = u.get("input_tokens", 0)
            c_c = u.get("cache_creation_input_tokens", 0)
            c_r = u.get("cache_read_input_tokens", 0)
            o_t = u.get("output_tokens", 0)
            inp += i_t
            cc += c_c
            cr += c_r
            out += o_t
            peak = max(peak, i_t + c_c + c_r)
            if turns > 1 and c_c >= 15000:
                spikes += 1
                spike_cc += c_c
            models[m.get("model", "unknown")] += 1
    eff = inp + 1.25 * cc + 0.1 * cr + 5.0 * out
    return {
        "turns": turns, "in": inp, "cc": cc, "cr": cr, "out": out, "peak": peak, "eff": eff,
        "models": models, "chars": chars, "images": images,
        "tool_turns": tool_turns, "serial_turns": serial_turns,
        "spikes": spikes, "spike_cc": spike_cc,
    }


def merge_metrics(items: list[dict]) -> dict:
    merged: dict = {
        "turns": 0, "in": 0, "cc": 0, "cr": 0, "out": 0, "peak": 0, "eff": 0.0, "top_eff": 0.0,
        "models": Counter(), "chars": {}, "images": 0,
        "tool_turns": 0, "serial_turns": 0, "spikes": 0, "spike_cc": 0,
    }
    for it in items:
        for k in ("turns", "in", "cc", "cr", "out", "eff", "top_eff", "images",
                  "tool_turns", "serial_turns", "spikes", "spike_cc"):
            merged[k] += it.get(k, 0)
        merged["peak"] = max(merged["peak"], it["peak"])
        merged["models"].update(it["models"])
        for tk, (ch, cnt) in it["chars"].items():
            v = merged["chars"].setdefault(tk, [0, 0])
            v[0] += ch
            v[1] += cnt
    return merged


def print_tool_breakdown(label: str, m: dict) -> None:
    total = sum(v[0] for v in m["chars"].values())
    img_note = f" (+ {m['images']} images)" if m["images"] else ""
    print(f"text tool results of {label}: {total} chars{img_note}")
    for k, (c, n) in sorted(m["chars"].items(), key=lambda kv: -kv[1][0])[:6]:
        print(f"  {k:28} {c:7d} chars  {n:3d} calls  {c // n:6d}/call")


def claude_part(n: int) -> None:
    proj = Path.home() / ".claude/projects" / ("-" + str(ROOT).strip("/").replace("/", "-"))
    try:
        if not proj.is_dir():
            return
        files = sorted(proj.glob("*.jsonl"), key=lambda p: p.stat().st_mtime)[-n:]
    except PermissionError as e:
        print(f"## claude sessions (skipped: {e})")
        return
    print("## claude sessions (newest last; parent + subagents, ADR 0032)")
    print(f"{'session':8} {'subs':>4} {'turns':>6} {'p_max':>7} {'eff_M':>6} {'sub%':>5} {'out':>7} {'nonOp%':>6}")
    all_parent: list[dict] = []
    all_sub: list[dict] = []
    heaviest_lbl, heaviest_eff, heaviest_m = "", 0.0, None
    newest_lbl, newest_m = "", None
    for f in files:
        pm = parse_jsonl_metrics(f)
        if not pm["turns"]:
            continue
        d = proj / f.stem
        sub_ms = [parse_jsonl_metrics(sf) for sf in sorted(d.rglob("*.jsonl"))] if d.is_dir() else []
        sub_ms = [s for s in sub_ms if s["turns"]]
        sm = merge_metrics(sub_ms)
        tot = merge_metrics([pm, sm])
        all_parent.append(pm)
        all_sub.extend(sub_ms)
        sub_pct = 100.0 * sm["eff"] / tot["eff"] if tot["eff"] else 0.0
        opus_t = sum(cnt for mdl, cnt in tot["models"].items() if "opus" in mdl.lower())
        non_opus_pct = 100.0 * (tot["turns"] - opus_t) / tot["turns"] if tot["turns"] else 0.0
        print(f"{f.stem[:8]} {len(sub_ms):4d} {tot['turns']:6d} {pm['peak']:7d} "
              f"{tot['eff'] / 1e6:6.2f} {sub_pct:4.0f}% {tot['out']:7d} {non_opus_pct:5.0f}%")
        if tot["eff"] > heaviest_eff:
            heaviest_lbl, heaviest_eff, heaviest_m = f.stem[:8], tot["eff"], tot
        newest_lbl, newest_m = f.stem[:8], tot
    if all_parent:
        gp = merge_metrics(all_parent)
        gs = merge_metrics(all_sub)
        gt = merge_metrics([gp, gs])
        ge = gt["eff"] or 1.0
        serial_pct = 100.0 * gt["serial_turns"] / gt["tool_turns"] if gt["tool_turns"] else 0.0
        opus_t = sum(cnt for mdl, cnt in gt["models"].items() if "opus" in mdl.lower())
        non_opus_pct = 100.0 * (gt["turns"] - opus_t) / gt["turns"] if gt["turns"] else 0.0
        print(f"summary ({len(all_parent)} sessions): eff={gt['eff'] / 1e6:.2f}M "
              f"(parent {gp['eff'] / 1e6:.2f}M, subs {gs['eff'] / 1e6:.2f}M / {100 * gs['eff'] / ge:.0f}%)")
        print(f"  cost mix: cache_create {100 * 1.25 * gt['cc'] / ge:.0f}%, "
              f"cache_read {100 * 0.1 * gt['cr'] / ge:.0f}%, "
              f"output {100 * 5.0 * gt['out'] / ge:.0f}%")
        print(f"  efficiency: non-Opus turns {non_opus_pct:.1f}%, "
              f"1-tool/turn serial {serial_pct:.1f}%, "
              f"cache spikes {gt['spikes']} ({gt['spike_cc']:,} cc)")
    if heaviest_m:
        print_tool_breakdown(f"{heaviest_lbl} (heaviest)", heaviest_m)
    if newest_m and newest_lbl != heaviest_lbl:
        print_tool_breakdown(f"{newest_lbl} (newest)", newest_m)


AGY_CONV_RE = re.compile(r'"conversationId":\s*"([0-9a-f-]{36})"')


def parse_agy_transcript(f: Path, conv_id: str) -> tuple[dict, str, list[str]]:
    """Parse one Antigravity CLI transcript.jsonl into the same metric schema as Claude."""
    chars: dict[str, list[int]] = {}
    models: Counter[str] = Counter()
    subs: list[str] = []
    turns = inp = cr = out = peak = tool_turns = serial_turns = polls = 0
    first_type = ""
    lines: list[dict] = []
    for raw in f.open(errors="replace"):
        try:
            lines.append(json.loads(raw))
        except json.JSONDecodeError:
            continue
    if lines:
        first_type = str(lines[0].get("type", ""))
    for i, r in enumerate(lines):
        if r.get("type") != "PLANNER_RESPONSE":
            continue
        turns += 1
        it = int(r.get("input_tokens") or 0)
        crt = int(r.get("cache_read_tokens") or 0)
        ot = int(r.get("output_tokens") or 0)
        inp += it
        cr += crt
        out += ot
        peak = max(peak, it + crt)
        models[str(r.get("model") or "unknown")] += 1
        tcs = r.get("tool_calls") or []
        if tcs:
            tool_turns += 1
            if len(tcs) == 1:
                serial_turns += 1
            for k, tc in enumerate(tcs):
                nm = str(tc.get("name") or "?")
                args = tc.get("args") or {}
                if nm in ("manage_task", "schedule"):
                    polls += 1
                if nm == "call_mcp_tool":
                    tn = str(args.get("ToolName") or "?").strip('"')
                    nm = "aq:" + tn
                elif nm == "run_command":
                    cmd = str(args.get("CommandLine") or "").strip('"').split()
                    nm = "cmd:" + (cmd[0][:12] if cmd else "?")
                if i + 1 + k < len(lines) and lines[i + 1 + k].get("type") == "GENERIC":
                    c = str(lines[i + 1 + k].get("content") or "")
                    v = chars.setdefault(nm, [0, 0])
                    v[0] += len(c)
                    v[1] += 1
            if any(tc.get("name") == "invoke_subagent" for tc in tcs):
                for j in range(i + 1, min(i + len(tcs) + 2, len(lines))):
                    c = str(lines[j].get("content") or "")
                    if "Created the following subagent:" in c:
                        for cid in AGY_CONV_RE.findall(c):
                            if cid != conv_id and cid not in subs:
                                subs.append(cid)
    eff = inp + 0.1 * cr + 5.0 * out
    top_eff = eff if any(is_top_tier_model(mdl) for mdl in models) else 0.0
    m = {
        "turns": turns, "in": inp, "cc": 0, "cr": cr, "out": out, "peak": peak, "eff": eff,
        "top_eff": top_eff, "models": models, "chars": chars, "images": 0,
        "tool_turns": tool_turns, "serial_turns": serial_turns, "polls": polls, "spikes": 0, "spike_cc": 0,
    }
    return m, first_type, subs


def is_top_tier_model(model: str) -> bool:
    ml = model.lower()
    return any(tok in ml for tok in ("opus", "neon", "pro"))


def agy_part(n: int) -> None:
    brain = Path.home() / ".gemini/antigravity-cli/brain"
    try:
        if not brain.is_dir():
            return
        dirs = sorted(brain.iterdir(), key=lambda p: p.stat().st_mtime)
    except PermissionError as e:
        print(f"## agy sessions (skipped: {e})")
        return
    parsed: dict[str, tuple[dict, str, list[str], float]] = {}
    child_ids: set[str] = set()
    repo_marker = ROOT.name
    for d in dirs:
        tf = d / ".system_generated/logs/transcript.jsonl"
        try:
            if not tf.is_file():
                continue
            head_text = tf.read_text(errors="replace")
            mtime = tf.stat().st_mtime
        except PermissionError:
            continue
        if repo_marker not in head_text:
            continue
        m, ftype, subs = parse_agy_transcript(tf, d.name)
        if not m["turns"]:
            continue
        parsed[d.name] = (m, ftype, subs, mtime)
        child_ids.update(subs)
    # Include subagents spawned by repo parents even if they only worked in another repo (e.g. publish-reviewer)
    for cid in list(child_ids):
        if cid in parsed:
            continue
        tf = brain / cid / ".system_generated/logs/transcript.jsonl"
        try:
            if not tf.is_file():
                continue
            mtime = tf.stat().st_mtime
            m, ftype, subs = parse_agy_transcript(tf, cid)
        except PermissionError:
            continue
        if m["turns"]:
            parsed[cid] = (m, ftype, subs, mtime)
            child_ids.update(subs)
    parents = [cid for cid, (_, ftype, _, _) in parsed.items()
               if cid not in child_ids and ftype == "USER_INPUT"][-n:]
    if not parents:
        return
    print("## agy sessions (newest last; parent + subagents, ADR 0032)")
    print(f"{'session':8} {'subs':>4} {'turns':>6} {'p_max':>7} {'s_max':>7} {'s_t':>4} {'eff_M':>6} {'sub%':>5} {'out':>7} {'nonTop':>6} {'ser%':>5}")
    all_parent: list[dict] = []
    all_sub: list[dict] = []
    since_parent: list[dict] = []
    since_sub: list[dict] = []
    over_pmax: list[str] = []
    over_smax: list[str] = []
    over_sturns: list[str] = []
    over_polls: list[str] = []
    last_retro = last_retro_file()
    last_mtime = last_retro.stat().st_mtime if last_retro else 0.0
    heaviest_lbl, heaviest_eff, heaviest_m = "", 0.0, None
    newest_lbl, newest_m = "", None
    for pid in parents:
        pm, _, subs, mtime = parsed[pid]
        sub_ms = [parsed[s][0] for s in subs if s in parsed]
        sm = merge_metrics(sub_ms)
        tot = merge_metrics([pm, sm])
        max_st = max((s["turns"] for s in sub_ms), default=0)
        tot_polls = pm.get("polls", 0) + sum(s.get("polls", 0) for s in sub_ms)
        all_parent.append(pm)
        all_sub.extend(sub_ms)
        if mtime > last_mtime + 60:
            since_parent.append(pm)
            since_sub.extend(sub_ms)
            if pm["peak"] > 150000:
                over_pmax.append(f"{pid[:8]}({pm['peak'] // 1000}k)")
            if sm["peak"] > 180000:
                over_smax.append(f"{pid[:8]}({sm['peak'] // 1000}k)")
            if max_st > 40:
                over_sturns.append(f"{pid[:8]}({max_st}t)")
            if tot_polls >= 5:
                over_polls.append(f"{pid[:8]}({tot_polls})")
        sub_pct = 100.0 * sm["eff"] / tot["eff"] if tot["eff"] else 0.0
        top_t = sum(cnt for mdl, cnt in tot["models"].items() if is_top_tier_model(mdl))
        non_top_pct = 100.0 * (tot["turns"] - top_t) / tot["turns"] if tot["turns"] else 0.0
        ser_pct = 100.0 * tot["serial_turns"] / tot["tool_turns"] if tot["tool_turns"] else 0.0
        print(f"{pid[:8]} {len(sub_ms):4d} {tot['turns']:6d} {pm['peak']:7d} {sm['peak']:7d} {max_st:4d} "
              f"{tot['eff'] / 1e6:6.2f} {sub_pct:4.0f}% {tot['out']:7d} {non_top_pct:5.0f}% {ser_pct:4.0f}%")
        if tot["eff"] > heaviest_eff:
            heaviest_lbl, heaviest_eff, heaviest_m = pid[:8], tot["eff"], tot
        newest_lbl, newest_m = pid[:8], tot
    if all_parent:
        gp = merge_metrics(all_parent)
        gs = merge_metrics(all_sub)
        gt = merge_metrics([gp, gs])
        ge = gt["eff"] or 1.0
        serial_pct = 100.0 * gt["serial_turns"] / gt["tool_turns"] if gt["tool_turns"] else 0.0
        top_t = sum(cnt for mdl, cnt in gt["models"].items() if is_top_tier_model(mdl))
        non_top_pct = 100.0 * (gt["turns"] - top_t) / gt["turns"] if gt["turns"] else 0.0
        print(f"summary ({len(all_parent)} sessions): eff={gt['eff'] / 1e6:.2f}M "
              f"(parent {gp['eff'] / 1e6:.2f}M, subs {gs['eff'] / 1e6:.2f}M / {100 * gs['eff'] / ge:.0f}%; "
              f"top {gt['top_eff'] / 1e6:.2f}M, nonTop {(gt['eff'] - gt['top_eff']) / 1e6:.2f}M / {100 * (gt['eff'] - gt['top_eff']) / ge:.0f}%)")
        print(f"  cost mix: input {100 * gt['in'] / ge:.0f}%, "
              f"cache_read {100 * 0.1 * gt['cr'] / ge:.0f}%, "
              f"output {100 * 5.0 * gt['out'] / ge:.0f}%")
        print(f"  efficiency: non-top turns {non_top_pct:.1f}%, "
              f"1-tool/turn serial {serial_pct:.1f}%")
        if since_parent and last_retro:
            sp = merge_metrics(since_parent)
            ss = merge_metrics(since_sub)
            st = merge_metrics([sp, ss])
            s_top = sum(cnt for mdl, cnt in st["models"].items() if is_top_tier_model(mdl))
            s_non = 100.0 * (st["turns"] - s_top) / st["turns"] if st["turns"] else 0.0
            s_ser = 100.0 * st["serial_turns"] / st["tool_turns"] if st["tool_turns"] else 0.0
            ste = st["eff"] or 1.0
            print(f"  since {last_retro.name} ({len(since_parent)} sessions): eff={st['eff'] / 1e6:.2f}M "
                  f"(top {st['top_eff'] / 1e6:.2f}M, nonTop {(st['eff'] - st['top_eff']) / 1e6:.2f}M / {100 * (st['eff'] - st['top_eff']) / ste:.0f}%), "
                  f"non-top {s_non:.1f}%, serial {s_ser:.1f}%")
            alerts = []
            if over_pmax:
                alerts.append(f"p_max>150k: {', '.join(over_pmax)}")
            if over_smax:
                alerts.append(f"s_max>180k: {', '.join(over_smax)}")
            if over_sturns:
                alerts.append(f"s_turns>40: {', '.join(over_sturns)}")
            if over_polls:
                alerts.append(f"poll>=5: {', '.join(over_polls)}")
            if s_non < 30.0:
                alerts.append(f"non-top {s_non:.1f}% < 30%")
            if s_ser > 75.0:
                alerts.append(f"serial {s_ser:.1f}% > 75%")
            if alerts:
                print(f"  [ALERT] {'; '.join(alerts)}")
    if heaviest_m:
        print_tool_breakdown(f"{heaviest_lbl} (heaviest)", heaviest_m)
    if newest_m and newest_lbl != heaviest_lbl:
        print_tool_breakdown(f"{newest_lbl} (newest)", newest_m)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sessions", type=int, default=8)
    a = ap.parse_args()
    repo_part()
    tool_counts()
    problem_table()
    claude_part(a.sessions)
    agy_part(a.sessions)


if __name__ == "__main__":
    main()
