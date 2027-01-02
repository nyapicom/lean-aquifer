"""Make the memo (dogfood/Memo/*.lean) importable and searchable (ADR 0016: private recording).

Usage: python3 dogfood/memo_sync.py               (after editing dogfood/Memo)
       python3 dogfood/memo_sync.py --provenance  (after committing them: step 3 only)
       python3 dogfood/memo_sync.py --full        (ignore incremental cache and rebuild all)

1. Links dogfood/Memo into the served project as the Lake library `AquiferMemo`
   (module `AquiferMemo.<File>`), compiles only changed memo modules (and their intra-memo
   dependents) in one process with key computation (`aquifer-keys --compile`), and updates the
   umbrella `AquiferMemo.olean` (`aquifer-keys --umbrella`) when the module list changes.
2. Writes the memo corpus for the index (ingest/work/serve/memo-*.ndjson): the memo theorems with
   their statement keys, their role ("memo"), and the memo constants as corpus-local.
3. Writes memo-provenance.ndjson: for each memo declaration, the commit that added its first line
   (date, subject, Co-Authored-By model) and the Lean/Mathlib versions it was built with. Search
   results show it as `provenance` (AGENTS.md invariant 6; dogfood friction 2026-12-02).
A running Aquifer MCP server picks the new memo up at its next tool call (it watches the corpus
files); work files then `import AquiferMemo.<File>`.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WORK = os.path.join(ROOT, "ingest", "work")
SERVED = os.path.join(WORK, "served")
OUT = os.path.join(WORK, "serve")
OLEAN_DIR = os.path.join(SERVED, ".lake", "build", "lib", "lean")
KEYS_BIN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "aquifer-keys")
STATE_PATH = os.path.join(OUT, "memo-state.json")
STATE_VERSION = 1
LIB = '\n[[lean_lib]]\nname = "AquiferMemo"\n'


def run(cmd: list[str], env: dict[str, str] | None = None) -> None:
    print("+", " ".join(cmd), file=sys.stderr)
    subprocess.run(cmd, cwd=SERVED, env=env, check=True)


def _extract_errors(output: str) -> list[str]:
    out, errors, keep = output.splitlines(), [], False
    for line in out:
        if line.startswith("error:") or re.match(r"^[^:\s][^:]*:\d+:\d+:\s*error:", line):
            keep = True
        elif re.match(r"^(warning:|info:|[✔⚠✖]|\S+ \[\d+/\d+\]|[^:\s][^:]*:\d+:\d+:\s*(warning|info):)", line):
            keep = False
        if keep:
            errors.append(line)
    return errors


def _report_compile_failure(output: str, label: str) -> None:
    out = output.splitlines()
    errors = _extract_errors(output)
    print("\n".join(errors or out[-40:]), file=sys.stderr)
    if any("Unknown identifier" in l or "Unknown constant" in l or "unknown" in l.lower() for l in errors):
        print("memo_sync: an unknown name in a memo file usually means a missing import: the work file's "
              "`check` sees every served module. `search(name=…)` gives the name's module; add it to the "
              "memo's imports (`search(source=\"memo:<Topic>\")` shows them under `layout`).", file=sys.stderr)
    if any("failed to synthesize" in l and "Decidable" in l for l in errors):
        print("memo_sync: a `Decidable` instance not found in a memo file usually means the lemma relied on the "
              "work file's `open scoped Classical`: put `open scoped Classical in` before it (Erdős 70 friction 5; "
              "`check(imports=…, only=[…])` lists such opens in `opens_in_effect`).", file=sys.stderr)
    n_err = len([l for l in errors if l.startswith("error:") or re.match(r"^[^:\s][^:]*:\d+:\d+:\s*error:", l)])
    sys.exit(f"memo_sync: {label} failed ({n_err} errors)")


def build(target: str = "AquiferMemo") -> None:
    """`lake build <target>`; on failure only the Lean errors, not a traceback after pages of
    build output (Erdős 65 friction 19). An unknown name in a memo file that the work file's
    `check` accepted is usually a missing import: the resident environment loads everything
    (friction 17, 50)."""
    cmd = ["lake", "build", target]
    print("+", " ".join(cmd), file=sys.stderr)
    p = subprocess.run(cmd, cwd=SERVED, capture_output=True, text=True)
    if p.returncode == 0:
        return
    _report_compile_failure(p.stdout + p.stderr, f"lake build {target}")


DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)")
DIFF_DECL = re.compile(r"(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+(\S+)")
MEMO_IMPORT = re.compile(r"^\s*import\s+AquiferMemo\.([A-Za-z0-9_']+)\b")


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def sha256_file(path: str) -> str | None:
    if not os.path.isfile(path):
        return None
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def keys_bin_sig() -> str | None:
    if not os.path.isfile(KEYS_BIN):
        return None
    st = os.stat(KEYS_BIN)
    return f"{st.st_size}:{st.st_mtime_ns}"


def read_text(path: str) -> str:
    with open(path, encoding="utf-8") as f:
        return f.read()


def parse_lean_options(lakefile_path: str) -> list[str]:
    """Extract `[leanOptions]` from lakefile.toml as `-Dkey=value` flags (Python 3.9 compatible)."""
    if not os.path.isfile(lakefile_path):
        return []
    opts: list[str] = []
    in_section = False
    for raw in read_text(lakefile_path).splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        if line.startswith("["):
            in_section = (line == "[leanOptions]")
            continue
        if not in_section or "=" not in line:
            continue
        k, v = (part.strip() for part in line.split("=", 1))
        if v.startswith('"') and v.endswith('"'):
            v = v[1:-1]
        opts.append(f"-D{k}={v}")
    return opts


def parse_memo_imports(memo_dir: str, mods: list[str]) -> dict[str, list[str]]:
    """Return `mod -> [imported AquiferMemo modules]` for each module in `mods`."""
    mod_set = set(mods)
    deps: dict[str, list[str]] = {}
    for m in mods:
        found: list[str] = []
        path = os.path.join(memo_dir, m + ".lean")
        with open(path, encoding="utf-8") as f:
            for line in f:
                match = MEMO_IMPORT.match(line)
                if match and match.group(1) in mod_set and match.group(1) not in found:
                    found.append(match.group(1))
        deps[m] = found
    return deps


def dirty_with_dependents(directly_dirty: set[str], deps: dict[str, list[str]]) -> set[str]:
    """Expand `directly_dirty` to include all transitive intra-memo dependents."""
    rdeps: dict[str, list[str]] = {}
    for m, imps in deps.items():
        for imp in imps:
            rdeps.setdefault(imp, []).append(m)
    dirty = set(directly_dirty)
    stack = list(directly_dirty)
    while stack:
        cur = stack.pop()
        for nxt in rdeps.get(cur, ()):
            if nxt not in dirty:
                dirty.add(nxt)
                stack.append(nxt)
    return dirty


def topo_order(targets: set[str], deps: dict[str, list[str]]) -> list[str]:
    """Deterministic topological order of `targets` respecting `deps` (dependencies first)."""
    remaining = {m: set(deps.get(m, ())) & targets for m in targets}
    order: list[str] = []
    while remaining:
        ready = sorted(m for m, ds in remaining.items() if not ds)
        if not ready:
            # Cycle fallback (Lean forbids cycles, but never loop forever)
            order.extend(sorted(remaining))
            break
        for m in ready:
            order.append(m)
            del remaining[m]
        for ds in remaining.values():
            ds.difference_update(ready)
    return order


def env_versions() -> str:
    lean_v = read_text(os.path.join(SERVED, "lean-toolchain")).strip().split(":")[-1]
    manifest = json.loads(read_text(os.path.join(SERVED, "lake-manifest.json")))
    rev = next((p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"), "?")
    return f"Lean {lean_v}, Mathlib {rev[:8]}"


def memo_decls() -> list[tuple[str, str, str]]:
    """(name, short name, file) of each declaring line of the memo files, first occurrence only."""
    out, seen = [], set()
    memo = os.path.join(HERE, "Memo")
    for fn in sorted(os.listdir(memo)):
        if not fn.endswith(".lean"):
            continue
        for line in read_text(os.path.join(memo, fn)).splitlines():
            m = DECL.match(line)
            if not m:
                continue
            short = m.group(1).removeprefix("AquiferMemo.")
            name = "AquiferMemo." + short
            if name not in seen:
                seen.add(name)
                out.append((name, short, fn))
    return out


def provenance(names: set[str] | None) -> dict[str, dict]:
    """name -> where the memo declaration came from: the first commit whose diff has its declaring
    line, and the last one if it changed since. Uses one `git log -p -U0` over `dogfood/Memo`
    instead of one `git log -G` per declaration (5.5 s -> 0.08 s; fix cycle 23)."""
    decls = [d for d in memo_decls() if names is None or d[0] in names]
    raw = git(
        "log",
        "--format=%x1e%H%x00%s%x00%as%x00%(trailers:key=Co-Authored-By,valueonly,separator=%x2C)",
        "-p", "-U0", "--no-color", "--", "dogfood/Memo",
    )
    commits: dict[str, dict] = {}
    hits: dict[str, list[str]] = {}
    for chunk in raw.split("\x1e"):
        if not chunk:
            continue
        header, _, diff = chunk.partition("\n")
        parts = header.split("\0")
        if len(parts) != 4:
            continue
        sha, subject, date, trailers = parts
        models = [re.sub(r"\s*<.*", "", t).strip() for t in trailers.split(",") if t.strip()]
        commits[sha] = {
            "from": re.split(r"; |\. ", subject)[0][:120],
            "date": date,
            "commit": sha[:7],
            **({"model": ", ".join(models)} if models else {}),
        }
        seen_in_commit: set[str] = set()
        for line in diff.splitlines():
            if not line or line[0] not in "+-" or line.startswith(("+++ ", "--- ")):
                continue
            for m in DIFF_DECL.finditer(line[1:]):
                tok = m.group(1)
                if tok not in seen_in_commit:
                    seen_in_commit.add(tok)
                    hits.setdefault(tok, []).append(sha)
    out: dict[str, dict] = {}
    env = env_versions()
    for name, short, fn in decls:
        s = hits.get(short, [])
        if not s:
            out[name] = {"commit": None, "note": "not committed yet", "file": f"Memo/{fn}", "env": env}
            continue
        prov = dict(commits[s[-1]])
        if len(s) > 1:
            last = commits[s[0]]
            prov["changed"] = f"{last['date']} {last['commit']}"
        out[name] = {**prov, "file": f"Memo/{fn}", "env": env}
    return out


def memo_names() -> set[str]:
    names = os.path.join(OUT, "memo-names.ndjson")
    return {".".join(json.loads(l)["n"]) for l in read_text(names).splitlines() if l.strip()}


def write_atomic(path: str, content: str, *, only_if_changed: bool = False) -> bool:
    if only_if_changed and os.path.isfile(path):
        try:
            if read_text(path) == content:
                return False
        except OSError:
            pass
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(content)
    os.replace(tmp, path)
    return True


def write_provenance(prov: dict[str, dict] | None = None, *, only_if_changed: bool = False) -> bool:
    names = memo_names()
    prov = provenance(names) if prov is None else {n: p for n, p in prov.items() if n in names}
    content = "".join(json.dumps({"n": n, **p}, ensure_ascii=False) + "\n" for n, p in sorted(prov.items()))
    return write_atomic(os.path.join(OUT, "memo-provenance.ndjson"), content, only_if_changed=only_if_changed)


def get_lean_path(state: dict) -> str:
    key = ":".join(
        sha256_file(os.path.join(SERVED, f)) or ""
        for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
    )
    if state.get("lean_path_key") == key and state.get("lean_path"):
        return state["lean_path"]
    p = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=SERVED, capture_output=True, text=True, check=True)
    lp = p.stdout.strip()
    state["lean_path_key"] = key
    state["lean_path"] = lp
    return lp


def write_umbrella(mods: list[str], lean_env: dict[str, str]) -> None:
    root_lean = os.path.join(SERVED, "AquiferMemo.lean")
    content = "".join(f"import AquiferMemo.{m}\n" for m in mods)
    write_atomic(root_lean, content, only_if_changed=True)
    olean = os.path.join(OLEAN_DIR, "AquiferMemo.olean")
    cmd = [KEYS_BIN, "--umbrella", olean, "AquiferMemo", *(f"AquiferMemo.{m}" for m in mods)]
    print("+", " ".join(cmd[:5]), f"({len(mods)} modules)", file=sys.stderr)
    subprocess.run(cmd, cwd=SERVED, env=lean_env, check=True)


def compile_and_key_module(mod: str, lean_env: dict[str, str], lean_opts: list[str]) -> dict:
    src = os.path.join(SERVED, "AquiferMemo", mod + ".lean")
    olean = os.path.join(OLEAN_DIR, "AquiferMemo", mod + ".olean")
    ilean = os.path.join(OLEAN_DIR, "AquiferMemo", mod + ".ilean")
    with tempfile.TemporaryDirectory() as td:
        names_p = os.path.join(td, "names.ndjson")
        local_p = os.path.join(td, "local.ndjson")
        keys_p = os.path.join(td, "keys.ndjson")
        cmd = [
            KEYS_BIN, "--compile", src, f"AquiferMemo.{mod}", "AquiferMemo",
            olean, names_p, local_p, keys_p, "--ilean", ilean, "--l2", *lean_opts,
        ]
        print("+", f"aquifer-keys --compile AquiferMemo.{mod}", file=sys.stderr)
        p = subprocess.run(cmd, cwd=SERVED, env=lean_env, capture_output=True, text=True)
        if p.returncode != 0:
            combined = p.stdout + p.stderr
            # If an external dependency `.olean` is missing (e.g. a new FormalConjectures import),
            # let Lake build it once and retry `--compile`.
            if "object file" in combined and "does not exist" in combined:
                build(f"AquiferMemo.{mod}")
                p = subprocess.run(cmd, cwd=SERVED, env=lean_env, capture_output=True, text=True)
            if p.returncode != 0:
                _report_compile_failure(p.stdout + p.stderr, f"compile AquiferMemo.{mod}")
        if p.stderr:
            sys.stderr.write(p.stderr)
        names_lines = [l for l in read_text(names_p).splitlines() if l.strip()]
        local_lines = [l for l in read_text(local_p).splitlines() if l.strip()]
        keys_lines = [l for l in read_text(keys_p).splitlines() if l.strip()]
    return {
        "src_sha": sha256_file(src),
        "olean_sha": sha256_file(olean),
        "names": names_lines,
        "locals": local_lines,
        "keys": keys_lines,
    }


def load_state(env_ver: str, bin_sig: str | None, lean_opts: list[str]) -> dict | None:
    if not os.path.isfile(STATE_PATH):
        return None
    try:
        st = json.loads(read_text(STATE_PATH))
    except (OSError, json.JSONDecodeError):
        return None
    if (st.get("version") != STATE_VERSION or st.get("env") != env_ver
            or st.get("keys_bin") != bin_sig or st.get("lean_opts") != lean_opts):
        return None
    return st


def seed_state_from_full_collect(
    mods: list[str], lean_env: dict[str, str], env_ver: str, bin_sig: str | None,
    lean_opts: list[str], state: dict,
) -> dict:
    """Seed per-module cache from existing `.olean`s with one `aquifer-keys --collect` pass."""
    names_p = os.path.join(OUT, "memo-names.ndjson")
    local_p = os.path.join(OUT, "memo-local.ndjson")
    keys_tmp = os.path.join(OUT, "memo-keys.ndjson.tmp")
    with tempfile.TemporaryDirectory() as td:
        mod_locals_p = os.path.join(td, "mod-locals.ndjson")
        run([
            KEYS_BIN, "-", "AquiferMemo", names_p, keys_tmp,
            "--l2", "--collect", "--local", local_p, "--mod-locals", mod_locals_p,
        ], env=lean_env)
        by_mod_names: dict[str, list[str]] = {m: [] for m in mods}
        by_mod_keys: dict[str, list[str]] = {m: [] for m in mods}
        by_mod_locals: dict[str, list[str]] = {m: [] for m in mods}
        names_lines = [l for l in read_text(names_p).splitlines() if l.strip()]
        keys_lines = [l for l in read_text(keys_tmp).splitlines() if l.strip()]
        for nl, kl in zip(names_lines, keys_lines):
            mod_parts = json.loads(nl)["mod"]
            if len(mod_parts) == 2 and mod_parts[0] == "AquiferMemo" and mod_parts[1] in by_mod_names:
                by_mod_names[mod_parts[1]].append(nl)
                by_mod_keys[mod_parts[1]].append(kl)
        for line in read_text(mod_locals_p).splitlines():
            if not line.strip():
                continue
            j = json.loads(line)
            mod_parts = j["mod"]
            if len(mod_parts) == 2 and mod_parts[0] == "AquiferMemo" and mod_parts[1] in by_mod_locals:
                by_mod_locals[mod_parts[1]].append(json.dumps(j["n"], separators=(",", ":"), ensure_ascii=False))
    modules: dict[str, dict] = {}
    for m in mods:
        src = os.path.join(SERVED, "AquiferMemo", m + ".lean")
        olean = os.path.join(OLEAN_DIR, "AquiferMemo", m + ".olean")
        modules[m] = {
            "src_sha": sha256_file(src),
            "olean_sha": sha256_file(olean),
            "names": sorted(by_mod_names[m]),
            "locals": sorted(by_mod_locals[m]),
            "keys": by_mod_keys[m],
        }
    return {
        "version": STATE_VERSION,
        "env": env_ver,
        "keys_bin": bin_sig,
        "lean_opts": lean_opts,
        "lean_path_key": state.get("lean_path_key"),
        "lean_path": state.get("lean_path"),
        "mods": mods,
        "modules": modules,
    }


def write_corpus_outputs(mods: list[str], state: dict) -> str:
    """Merge per-module entries into memo-{names,local,sources,provenance,keys}.ndjson."""
    pairs: list[tuple[str, str]] = []
    all_locals: list[str] = []
    for m in mods:
        entry = state["modules"][m]
        pairs.extend(zip(entry["names"], entry["keys"]))
        all_locals.extend(entry["locals"])
    pairs.sort(key=lambda pair: pair[0])
    all_locals.sort()

    names_path = os.path.join(OUT, "memo-names.ndjson")
    local_path = os.path.join(OUT, "memo-local.ndjson")
    sources_path = os.path.join(OUT, "memo-sources.ndjson")
    keys_path = os.path.join(OUT, "memo-keys.ndjson")

    names_text = "".join(n + "\n" for n, _ in pairs)
    local_text = "".join(l + "\n" for l in all_locals)
    sources_text = "".join(
        json.dumps({"n": json.loads(n)["n"], "role": "memo", "sources": []}) + "\n"
        for n, _ in pairs
    )
    keys_text = "".join(k + "\n" for _, k in pairs)

    write_atomic(names_path, names_text)
    write_atomic(local_path, local_text)
    write_atomic(sources_path, sources_text)
    write_provenance()
    write_atomic(STATE_PATH, json.dumps(state, ensure_ascii=False))
    write_atomic(keys_path, keys_text)  # last: the server reloads when this file changes
    return keys_path


def main() -> None:
    if not os.path.isdir(SERVED):
        sys.exit("Memo sync requires the developer project in ingest/work/served. "
                 "For a standalone MCP demo, run 'sh demo.sh' from the repository root. See HUMAN.md.")
    if sys.argv[1:] == ["--provenance"]:
        # After committing memo changes: only the commits changed, so skip the build (milliseconds).
        # A sync run before the commit records "not committed yet" (2026-12-02 retro 4).
        write_provenance()
        return
    force_full = "--full" in sys.argv[1:]

    link = os.path.join(SERVED, "AquiferMemo")
    if not os.path.islink(link):
        os.symlink(os.path.join(HERE, "Memo"), link)
    lakefile = os.path.join(SERVED, "lakefile.toml")
    if 'name = "AquiferMemo"' not in read_text(lakefile):
        with open(lakefile, "a", encoding="utf-8") as f:
            f.write(LIB)

    memo_dir = os.path.join(HERE, "Memo")
    mods = sorted(f[:-5] for f in os.listdir(memo_dir) if f.endswith(".lean"))
    env_ver = env_versions()
    bin_sig = keys_bin_sig()
    lean_opts = parse_lean_options(lakefile)

    t0 = time.monotonic()
    state = None if force_full else load_state(env_ver, bin_sig, lean_opts)
    umbrella_olean = os.path.join(OLEAN_DIR, "AquiferMemo.olean")
    umbrella_lean = os.path.join(SERVED, "AquiferMemo.lean")
    expected_outputs = [
        os.path.join(OUT, f)
        for f in ("memo-names.ndjson", "memo-local.ndjson", "memo-sources.ndjson",
                  "memo-provenance.ndjson", "memo-keys.ndjson")
    ]

    if state is None:
        # Cold start (or `--full`, or toolchain/keys binary changed): compile any missing/stale
        # modules, refresh umbrella, and seed the per-module cache with one `--collect` pass.
        scratch_state: dict = {}
        lp = get_lean_path(scratch_state)
        lean_env = {**os.environ, "LEAN_PATH": lp}
        deps = parse_memo_imports(memo_dir, mods)
        stale: set[str] = set()
        for m in mods:
            src = os.path.join(memo_dir, m + ".lean")
            olean = os.path.join(OLEAN_DIR, "AquiferMemo", m + ".olean")
            if force_full or not os.path.isfile(olean) or os.path.getmtime(olean) < os.path.getmtime(src):
                stale.add(m)
        stale = dirty_with_dependents(stale, deps)
        compiled: dict[str, dict] = {}
        for m in topo_order(stale, deps):
            compiled[m] = compile_and_key_module(m, lean_env, lean_opts)
        write_umbrella(mods, lean_env)
        t1 = time.monotonic()
        if len(compiled) == len(mods):
            state = {
                "version": STATE_VERSION,
                "env": env_ver,
                "keys_bin": bin_sig,
                "lean_opts": lean_opts,
                "lean_path_key": scratch_state.get("lean_path_key"),
                "lean_path": scratch_state.get("lean_path"),
                "mods": mods,
                "modules": compiled,
            }
        else:
            state = seed_state_from_full_collect(mods, lean_env, env_ver, bin_sig, lean_opts, scratch_state)
        keys = write_corpus_outputs(mods, state)
        t2 = time.monotonic()
        print(f"memo_sync: cold seed ({len(stale)} built), build {t1 - t0:.1f} s, "
              f"collect/keys {t2 - t1:.1f} s, total {t2 - t0:.1f} s", file=sys.stderr)
        print(keys)
        return

    # Incremental path
    deps = parse_memo_imports(memo_dir, mods)
    cached_mods = state.get("modules", {})
    directly_dirty: set[str] = set()
    for m in mods:
        src = os.path.join(memo_dir, m + ".lean")
        olean = os.path.join(OLEAN_DIR, "AquiferMemo", m + ".olean")
        entry = cached_mods.get(m)
        src_sha = sha256_file(src)
        olean_sha = sha256_file(olean)
        if (entry is None or entry.get("src_sha") != src_sha
                or olean_sha is None or entry.get("olean_sha") != olean_sha):
            directly_dirty.add(m)
    dirty = dirty_with_dependents(directly_dirty, deps)
    removed = set(cached_mods) - set(mods)
    expected_root = "".join(f"import AquiferMemo.{m}\n" for m in mods)
    umbrella_needed = (
        state.get("mods") != mods
        or not os.path.isfile(umbrella_olean)
        or not os.path.isfile(umbrella_lean)
        or read_text(umbrella_lean) != expected_root
    )
    outputs_missing = not all(os.path.isfile(p) for p in expected_outputs)

    if not dirty and not removed and not umbrella_needed and not outputs_missing:
        prov_changed = write_provenance(only_if_changed=True)
        dt = time.monotonic() - t0
        note = ", provenance updated" if prov_changed else ""
        print(f"memo_sync: up to date (0 changed{note}), total {dt:.2f} s", file=sys.stderr)
        print(os.path.join(OUT, "memo-keys.ndjson"))
        return

    lp = get_lean_path(state)
    lean_env = {**os.environ, "LEAN_PATH": lp}
    for m in topo_order(dirty, deps):
        cached_mods[m] = compile_and_key_module(m, lean_env, lean_opts)
    for m in removed:
        cached_mods.pop(m, None)
    if umbrella_needed:
        write_umbrella(mods, lean_env)
        state["mods"] = mods
    t1 = time.monotonic()
    keys = write_corpus_outputs(mods, state)
    t2 = time.monotonic()
    print(f"memo_sync: {len(dirty)} compiled+keyed, {len(removed)} removed, "
          f"compile/keys {t1 - t0:.1f} s, write/provenance {t2 - t1:.2f} s, total {t2 - t0:.1f} s",
          file=sys.stderr)
    print(keys)


if __name__ == "__main__":
    main()
