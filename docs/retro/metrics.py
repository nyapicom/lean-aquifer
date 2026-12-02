"""Numbers for the retrospective (docs/retro/README.md). Read-only; prints to stdout.

Usage: python3 docs/retro/metrics.py [--sessions N]

Repo part: size of what every session reads, size of the current-rule documents,
ADR count, open fix candidates, logs since the last retro.
Claude part (when the local transcript directory exists): per session, assistant
turns, context read per turn (cache reads / turns, a proxy for the context size),
and output tokens. Codex sessions are not covered.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ALWAYS_READ = ["CLAUDE.md", "AGENTS.md"]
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
    open_cands = [l for l in plan.splitlines() if re.match(r"\s+- \[[0-9—]+\]", l)]
    print(f"open fix candidates in the plan: {len(open_cands)}")
    retros = sorted((ROOT / "docs/retro").glob("20*.md"))
    last = retros[-1].name[:10] if retros else "0000-00-00"
    last_mtime = retros[-1].stat().st_mtime if retros else 0
    logs = [p for p in (ROOT / "dogfood/log").glob("20*.md") if p.stat().st_mtime > last_mtime]
    print(f"last retro: {retros[-1].name if retros else '-'}; dogfood logs changed since: {len(logs)}")
    catches = (ROOT / "docs/retro/catches.md")
    if catches.exists():
        rows = [l for l in catches.read_text().splitlines() if re.match(r"\| 20\d\d-", l)]
        since = [r for r in rows if r[2:12] >= last]
        print(f"user catches: {len(rows)} total, {len(since)} on or after the last retro")


def claude_part(n: int) -> None:
    proj = Path.home() / ".claude/projects" / ("-" + str(ROOT).strip("/").replace("/", "-"))
    if not proj.is_dir():
        return
    print("## claude sessions (newest last)")
    files = sorted(proj.glob("*.jsonl"), key=lambda p: p.stat().st_mtime)[-n:]
    for f in files:
        turns = cache_read = out = 0
        for line in f.open():
            try:
                m = json.loads(line).get("message")
            except json.JSONDecodeError:
                continue
            u = m.get("usage") if isinstance(m, dict) else None
            if u:
                turns += 1
                cache_read += u.get("cache_read_input_tokens", 0) + u.get("input_tokens", 0)
                out += u.get("output_tokens", 0)
        if turns:
            print(f"{f.stem[:8]} turns {turns:4d}  context/turn {cache_read // turns:7d}  output {out:7d}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sessions", type=int, default=8)
    a = ap.parse_args()
    repo_part()
    claude_part(a.sessions)


if __name__ == "__main__":
    main()
