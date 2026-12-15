"""Index public repositories that hold Lean proofs laid out by problem number (ADR 0027).

Usage: python3 ingest/prior_art_sync.py   -> ingest/work/serve/prior-art.ndjson

One row per repository and problem: {"problem": "erdos:50", "repo", "license", "path", "url"}.
Only links and names are kept, no proof text (invariant 8: several of these repositories have no
license). Uses `gh api` (the git tree of each repository). Repositories whose layout does not
name the problem are found at query time by the code search instead (`aquifer_mcp/prior_art.py`).
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "work", "serve", "prior-art.ndjson")

# (repository, regex on paths whose group 1 is the Erdős problem number, what the path holds)
TREES = [
    ("plby/lean-proofs", r"^src/latest/ErdosProblems/Erdos(\d+)[a-z]?\.lean$", "proof"),
    ("ChironTheCentaur/formal-conjectures-proofs", r"^FormalConjecturesProofs/Erdos(\d+)FC\.lean$",
     "proof of formal-conjectures statements"),
    # verification bundles of erdosproblemaday.com; `bridge/` connects a proof to formal-conjectures
    ("pw/erdosproblemaday-verification", r"^(\d+)/[^/]+/bridge$", "verification bundle with a bridge to formal-conjectures"),
    # Palomar Challenge/Solution layout, one directory per problem (docs/related-systems.md)
    ("kubakos/lean-proofs", r"^Research/Erdos(\d+)$", "proof"),
]
# owners whose repositories are named by problem (`rh-lab-erdos50`)
REPO_NAMES = [("ChironTheCentaur", r"^rh-lab-erdos(\d+)(?:-|$)")]


def gh(*args: str):
    return json.loads(subprocess.run(["gh", "api", *args], check=True, capture_output=True, text=True).stdout)


def license_of(repo: str) -> str:
    lic = gh(f"repos/{repo}").get("license") or {}
    return lic.get("spdx_id") or "none"


def main() -> None:
    rows = []
    for repo, pattern, kind in TREES:
        try:
            tree = gh(f"repos/{repo}/git/trees/HEAD?recursive=1")
            lic = license_of(repo)
        except subprocess.CalledProcessError as exc:
            print(f"{repo}: {exc.stderr.strip()[:200]}", file=sys.stderr)
            continue
        if tree.get("truncated"):
            print(f"{repo}: tree truncated, some problems missing", file=sys.stderr)
        seen = set()
        for t in tree["tree"]:
            m = re.match(pattern, t["path"])
            if m and (m.group(1), t["path"]) not in seen:
                seen.add((m.group(1), t["path"]))
                rows.append({"problem": f"erdos:{int(m.group(1))}", "repo": repo, "license": lic,
                             "path": t["path"], "kind": kind,
                             "url": f"https://github.com/{repo}/{'tree' if t['type'] == 'tree' else 'blob'}/HEAD/{t['path']}"})
    for owner, pattern in REPO_NAMES:
        for r in gh(f"users/{owner}/repos?per_page=100", "--paginate"):
            m = re.match(pattern, r["name"])
            if m:
                rows.append({"problem": f"erdos:{int(m.group(1))}", "repo": r["full_name"],
                             "license": (r.get("license") or {}).get("spdx_id") or "none",
                             "path": "", "kind": "repository for this problem", "url": r["html_url"]})
    rows.sort(key=lambda r: (int(r["problem"].split(":")[1]), r["repo"], r["path"]))
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    print(f"{OUT}: {len(rows)} rows, {len({r['problem'] for r in rows})} problems")


if __name__ == "__main__":
    main()
