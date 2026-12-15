"""Make the memo (dogfood/Memo/*.lean) importable and searchable (ADR 0016: private recording).

Usage: python3 dogfood/memo_sync.py               (after editing dogfood/Memo)
       python3 dogfood/memo_sync.py --provenance  (after committing them: step 3 only)

1. Links dogfood/Memo into the served project as the Lake library `AquiferMemo`
   (module `AquiferMemo.<File>`), writes its root module and builds it.
2. Writes the memo corpus for the index (ingest/work/serve/memo-*.ndjson): the memo theorems with
   their statement keys, their role ("memo"), and the memo constants as corpus-local.
3. Writes memo-provenance.ndjson: for each memo declaration, the commit that added its first line
   (date, subject, Co-Authored-By model) and the Lean/Mathlib versions it was built with. Search
   results show it as `provenance` (AGENTS.md invariant 6; dogfood friction 2026-12-02).
A running Aquifer MCP server picks the new memo up at its next tool call (it watches the corpus
files); work files then `import AquiferMemo.<File>`.
"""
import json
import os
import re
import subprocess
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WORK = os.path.join(ROOT, "ingest", "work")
SERVED = os.path.join(WORK, "served")
OUT = os.path.join(WORK, "serve")
KEYS_BIN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "aquifer-keys")
LIB = '\n[[lean_lib]]\nname = "AquiferMemo"\n'


def run(cmd: list[str]) -> None:
    print("+", " ".join(cmd), file=sys.stderr)
    subprocess.run(cmd, cwd=SERVED, check=True)


def build(target: str = "AquiferMemo") -> None:
    """`lake build AquiferMemo`; on failure only the Lean errors, not a traceback after pages of
    build output (Erdős 65 friction 19). An unknown name in a memo file that the work file's
    `check` accepted is usually a missing import: the resident environment loads everything
    (friction 17, 50)."""
    cmd = ["lake", "build", target]
    print("+", " ".join(cmd), file=sys.stderr)
    p = subprocess.run(cmd, cwd=SERVED, capture_output=True, text=True)
    if p.returncode == 0:
        return
    out, errors, keep = (p.stdout + p.stderr).splitlines(), [], False
    for line in out:
        if line.startswith("error:"):
            keep = True
        elif re.match(r"^(warning:|info:|[✔⚠✖]|\S+ \[\d+/\d+\])", line):
            keep = False
        if keep:
            errors.append(line)
    print("\n".join(errors or out[-40:]), file=sys.stderr)
    if any("Unknown identifier" in l or "Unknown constant" in l or "unknown" in l.lower() for l in errors):
        print("memo_sync: an unknown name in a memo file usually means a missing import: the work file's "
              "`check` sees every served module. `search(name=…)` gives the name's module; add it to the "
              "memo's imports (`search(source=\"memo:<Topic>\")` shows them under `layout`).", file=sys.stderr)
    if any("failed to synthesize" in l and "Decidable" in l for l in errors):
        print("memo_sync: a `Decidable` instance not found in a memo file usually means the lemma relied on the "
              "work file's `open scoped Classical`: put `open scoped Classical in` before it (Erdős 70 friction 5; "
              "`check(imports=…, only=[…])` lists such opens in `opens_in_effect`).", file=sys.stderr)
    sys.exit(f"memo_sync: lake build {target} failed ({len([l for l in errors if l.startswith('error:')])} errors)")


DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)")


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def env_versions() -> str:
    lean_v = open(os.path.join(SERVED, "lean-toolchain")).read().strip().split(":")[-1]
    manifest = json.load(open(os.path.join(SERVED, "lake-manifest.json")))
    rev = next((p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"), "?")
    return f"Lean {lean_v}, Mathlib {rev[:8]}"


def commit_info(sha: str, cache: dict[str, dict]) -> dict:
    if sha not in cache:
        subject, date, trailers = git(
            "log", "-1", "--format=%s%x00%as%x00%(trailers:key=Co-Authored-By,valueonly,separator=%x2C)",
            sha).rstrip("\n").split("\0")
        models = [re.sub(r"\s*<.*", "", t).strip() for t in trailers.split(",") if t.strip()]
        cache[sha] = {"from": re.split(r"; |\. ", subject)[0][:120], "date": date, "commit": sha[:7],
                      **({"model": ", ".join(models)} if models else {})}
    return cache[sha]


def provenance(names: set[str]) -> dict[str, dict]:
    """name -> where the memo declaration came from: the first commit whose diff has its declaring
    line (git log -G over dogfood/Memo), and the last one if it changed since."""
    out: dict[str, dict] = {}
    cache: dict[str, dict] = {}
    env = env_versions()
    memo = os.path.join(HERE, "Memo")
    for fn in sorted(os.listdir(memo)):
        if not fn.endswith(".lean"):
            continue
        for line in open(os.path.join(memo, fn), encoding="utf-8"):
            m = DECL.match(line)
            if not m:
                continue
            short = m.group(1).removeprefix("AquiferMemo.")
            name = "AquiferMemo." + short
            if name not in names or name in out:
                continue
            pat = r"(theorem|lemma|def|abbrev|instance|structure|inductive)[[:space:]]+" + re.escape(short) + r"([[:space:]]|$)"
            shas = git("log", "--format=%H", "-G", pat, "--", "dogfood/Memo").split()
            if not shas:
                out[name] = {"commit": None, "note": "not committed yet", "file": f"Memo/{fn}", "env": env}
                continue
            prov = dict(commit_info(shas[-1], cache))
            if len(shas) > 1:
                last = commit_info(shas[0], cache)
                prov["changed"] = f"{last['date']} {last['commit']}"
            out[name] = {**prov, "file": f"Memo/{fn}", "env": env}
    return out


def write_provenance() -> None:
    names = os.path.join(OUT, "memo-names.ndjson")
    memo_names = {".".join(json.loads(l)["n"]) for l in open(names) if l.strip()}
    tmp = os.path.join(OUT, "memo-provenance.ndjson.tmp")
    with open(tmp, "w") as f:
        for n, prov in sorted(provenance(memo_names).items()):
            f.write(json.dumps({"n": n, **prov}, ensure_ascii=False) + "\n")
    os.replace(tmp, os.path.join(OUT, "memo-provenance.ndjson"))


def main() -> None:
    if sys.argv[1:] == ["--provenance"]:
        # After committing memo changes: only the commits changed, so skip the build (seconds).
        # A sync run before the commit records "not committed yet" (2026-12-02 retro 4).
        write_provenance()
        return
    link = os.path.join(SERVED, "AquiferMemo")
    if not os.path.islink(link):
        os.symlink(os.path.join(HERE, "Memo"), link)
    lakefile = os.path.join(SERVED, "lakefile.toml")
    if 'name = "AquiferMemo"' not in open(lakefile).read():
        with open(lakefile, "a") as f:
            f.write(LIB)
    mods = sorted(f[:-5] for f in os.listdir(os.path.join(HERE, "Memo")) if f.endswith(".lean"))
    with open(os.path.join(SERVED, "AquiferMemo.lean"), "w") as f:
        f.write("".join(f"import AquiferMemo.{m}\n" for m in mods))
    build()
    names, local = os.path.join(OUT, "memo-names.ndjson"), os.path.join(OUT, "memo-local.ndjson")
    run(["lake", "env", "lean", "--run", os.path.join(HERE, "memo_names.lean"), names, local])
    keys = os.path.join(OUT, "memo-keys.ndjson")
    # provenance (git log, ~17 s) while aquifer-keys imports the memo (~30 s): the sync took
    # 5 min in 2026-12-16-erdos83-ak.md friction 12
    prov = threading.Thread(target=write_provenance)
    prov.start()
    run(["lake", "env", KEYS_BIN, "-", "AquiferMemo", names, keys + ".tmp", "--l2", "--local", local])
    with open(os.path.join(OUT, "memo-sources.ndjson"), "w") as f:
        for line in open(names):
            if line.strip():
                f.write(json.dumps({"n": json.loads(line)["n"], "role": "memo", "sources": []}) + "\n")
    prov.join()
    os.replace(keys + ".tmp", keys)  # last: the server reloads when this file changes
    print(keys)


if __name__ == "__main__":
    main()
