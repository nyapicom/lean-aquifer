"""Numbers for the retrospective (docs/retro/README.md). Read-only; prints to stdout.

Usage: python3 docs/retro/metrics.py [--sessions N]

Repo part: size of what every session reads, size of the current-rule documents,
ADR count, open fix candidates, logs since the last retro.
Problem part: the `## 数字` block of each dogfood log (ADR 0025) as one row per problem; a `?` for
`check`, `verify` or a search count is filled (marked `*`) from the server's call log
`dogfood/calls.ndjson` (the calls around the log's work file), so that a stretch done by another
agent is counted too.
Claude part (when the local transcript directory exists): per session, assistant
turns, context read per turn (cache reads / turns, a proxy for the context size),
and output tokens; for the longest of them and the newest, tool-result characters per tool
(Bash split by its first word), so that the newest session can be compared with the longest. Codex sessions are not covered.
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
CURRENT_RULES = ["docs/development-plan.md", "dogfood/README.md", "docs/retro/README.md", "docs/spec.md"]


def size(rel: str) -> int:
    p = ROOT / rel
    return p.stat().st_size if p.exists() else 0


def repo_part() -> None:
    print("## repo")
    total = sum(size(f) for f in ALWAYS_READ)
    print(f"always read every session: {total} bytes ({', '.join(f'{f} {size(f)}' for f in ALWAYS_READ)})")
    for f in CURRENT_RULES:
        print(f"current rules: {f} {size(f)} bytes")
    adrs = sorted((ROOT / "docs/decisions").glob("[0-9][0-9][0-9][0-9]-*.md"))
    addenda = sum(len(re.findall(r"^## 追記", a.read_text(), re.M)) for a in adrs)
    print(f"ADRs: {len(adrs)} (sections titled 追記: {addenda})")
    plan = (ROOT / "docs/development-plan.md").read_text()
    open_cands = [l for l in plan.splitlines() if re.match(r"\s*(?:-|\d+\.) ", l) and re.search(r"`\[[0-9]+\|[0-9]", l)]
    print(f"open fix candidates in the plan: {len(open_cands)}")
    if size("docs/development-plan.md") > PLAN_LIMIT:
        print(f"WARNING: the development plan is over {PLAN_LIMIT} bytes; move what is done to the logs (ADR 0025)")
    # 2026-12-02.md, then 2026-12-02-2.md (a plain name sort puts "-2" first)
    retros = sorted((ROOT / "docs/retro").glob("20*.md"),
                    key=lambda p: (p.stem[:10], int(p.stem[11:] or 1)))
    last = retros[-1].name[:10] if retros else "0000-00-00"
    last_mtime = retros[-1].stat().st_mtime if retros else 0
    logs = [p for p in (ROOT / "dogfood/log").glob("20*.md") if p.stat().st_mtime > last_mtime]
    print(f"last retro: {retros[-1].name if retros else '-'}; dogfood logs changed since: {len(logs)}")
    catches = (ROOT / "docs/retro/catches.md")
    if catches.exists():
        rows = [l for l in catches.read_text().splitlines() if re.match(r"\| 20\d\d-", l)]
        print(f"user catches: {len(rows)} total, {len(rows) - catches_at(retros[-1]) if retros else len(rows)}"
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


def tool_breakdown(f: Path) -> None:
    names: dict[str, str] = {}
    chars: dict[str, list[int]] = {}
    for line in f.open():
        try:
            m = json.loads(line).get("message")
        except json.JSONDecodeError:
            continue
        content = m.get("content") if isinstance(m, dict) else None
        if not isinstance(content, list):
            continue
        for b in content:
            if b.get("type") == "tool_use":
                n = b["name"]
                if n == "Bash" and b["input"].get("command"):
                    n = "Bash:" + b["input"]["command"].split()[0][:12]
                names[b["id"]] = n
            elif b.get("type") == "tool_result":
                c = b.get("content")
                k = names.get(b.get("tool_use_id"), "?")
                v = chars.setdefault(k, [0, 0])
                v[0] += len(c if isinstance(c, str) else json.dumps(c, ensure_ascii=False))
                v[1] += 1
    total = sum(v[0] for v in chars.values())
    print(f"tool results of {f.stem[:8]}: {total} chars")
    for k, (c, n) in sorted(chars.items(), key=lambda kv: -kv[1][0])[:6]:
        print(f"  {k:28} {c:7d} chars  {n:3d} calls  {c // n:6d}/call")


def claude_part(n: int) -> None:
    proj = Path.home() / ".claude/projects" / ("-" + str(ROOT).strip("/").replace("/", "-"))
    if not proj.is_dir():
        return
    print("## claude sessions (newest last)")
    files = sorted(proj.glob("*.jsonl"), key=lambda p: p.stat().st_mtime)[-n:]
    longest, most = None, 0
    for f in files:
        turns = cache_read = out = peak = 0
        for line in f.open():
            try:
                m = json.loads(line).get("message")
            except json.JSONDecodeError:
                continue
            u = m.get("usage") if isinstance(m, dict) else None
            if u:
                turns += 1
                cache_read += u.get("cache_read_input_tokens", 0) + u.get("input_tokens", 0)
                peak = max(peak, u.get("cache_read_input_tokens", 0) + u.get("input_tokens", 0)
                           + u.get("cache_creation_input_tokens", 0))
                out += u.get("output_tokens", 0)
        if turns:
            print(f"{f.stem[:8]} turns {turns:4d}  context/turn {cache_read // turns:7d}  max {peak:7d}"
                  f"  output {out:7d}")
        if turns > most:
            longest, most = f, turns
    if longest:
        tool_breakdown(longest)
    if files and files[-1] != longest:
        tool_breakdown(files[-1])


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sessions", type=int, default=8)
    a = ap.parse_args()
    repo_part()
    tool_counts()
    problem_table()
    claude_part(a.sessions)


if __name__ == "__main__":
    main()
