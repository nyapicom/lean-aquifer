"""Build the read-only external lemma catalog (ADR 0033, Layer 1).

Usage:
    python3 ingest/external_catalog_sync.py [--out ingest/work/serve/external-catalog.ndjson]
                                            [--sources pnt,pfr,apap,camcombi,carleson,paperlib]

Fetches Apache-2.0 / MIT-licensed public Lean 4 libraries, filters out files or declarations
containing `sorry`, `axiom`, or `@[megatheorem*]` (AGENTS.md §2 invariants 3, 4, 8), and writes
one NDJSON line per public theorem/lemma (plus documented def/structure) with full provenance
(repo, commit, path, line, url, license, lean_toolchain, mathlib_only, topic, fetched_at).

The output is derived data under `ingest/work/serve/` (gitignored, invariant 5) and is loaded by
`server/aquifer_mcp/catalog.py` without compiling any external Lean code.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_OUT = os.path.join(HERE, "work", "serve", "external-catalog.ndjson")

ALLOWED_LICENSES = {"Apache-2.0", "MIT"}

# Libraries whose imports do not require porting custom upstream packages beyond Mathlib.
STANDARD_IMPORT_ROOTS = {
    "Mathlib", "Std", "Init", "Batteries", "Lean", "Aesop", "Qq", "Tactic", "Plausible",
}

# Pilot sources (ADR 0033). Each entry specifies a GitHub repo and path/subdir filters mapped to topics.
# For huge repositories like formal-papers (>100k blobs), `subdirs` queries per-subdir git trees directly.
SOURCES: dict[str, dict] = {
    "pnt": {
        "repo": "AlexKontorovich/PrimeNumberTheoremAnd",
        "include_prefixes": [
            ("PrimeNumberTheoremAnd/Mathlib/", "AnalyticNT"),
            ("PrimeNumberTheoremAnd/", "AnalyticNT"),
        ],
        "exclude_prefixes": [
            "PrimeNumberTheoremAnd/IEANTN/",
            "PrimeNumberTheoremAnd/Unused/",
            "PrimeNumberTheoremAnd/Tactic/",
            "examples/",
        ],
    },
    "pfr": {
        "repo": "teorth/pfr",
        "include_prefixes": [
            ("PFR/ForMathlib/Entropy/", "Entropy"),
            ("PFR/ForMathlib/", "AdditiveComb"),
            ("PFR/Mathlib/", "AdditiveComb"),
            ("PFR/", "AdditiveComb"),
        ],
        "exclude_prefixes": [
            "PFR/Tactic/",
            "PFRPalomar/",
        ],
    },
    "apap": {
        "repo": "YaelDillies/LeanAPAP",
        "include_prefixes": [
            ("APAP/Mathlib/", "AdditiveComb"),
            ("APAP/Prereqs/", "AdditiveComb"),
        ],
        "exclude_prefixes": [],
    },
    "camcombi": {
        "repo": "YaelDillies/LeanCamCombi",
        "include_prefixes": [
            ("CamCombi/", "Combinatorics"),
        ],
        "exclude_prefixes": [],
    },
    "carleson": {
        "repo": "fpvandoorn/carleson",
        "include_prefixes": [
            ("Carleson/ToMathlib/", "Analysis"),
        ],
        "exclude_prefixes": [],
    },
    "paperlib": {
        "repo": "google-deepmind/formal-papers",
        "subdirs": [
            ("PaperLib/NumberTheory/Sieve", "Sieve"),
            ("PaperLib/NumberTheory/ExplicitPrimeBounds", "AnalyticNT"),
            ("PaperLib/NumberTheory/SmoothNumbers", "AnalyticNT"),
            ("PaperLib/Combinatorics/Additive", "AdditiveComb"),
            ("PaperLib/Combinatorics/ExtremalGraphTheory", "ExtremalGraph"),
            ("PaperLib/Probability/AntiConcentration", "Probability"),
        ],
    },
}

# -- Pure-Python Lean source parser (tested offline in server/tests/) -----------------------------

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import(?:\s+all)?\s+([\w.«»]+)")
MODULE_DOC_RE = re.compile(r"/-!(.*?)-/", re.S)
DOC_RE = re.compile(r"/--(.*?)-/", re.S)
NS_RE = re.compile(r"^(namespace|end)\s+([^\s]+)")
ATTR_PREFIX = r"(?:@\[[^\]]*\]\s*)*"
DECL_RE = re.compile(
    r"^(?:@\[(?P<attrs>[^\]]*)\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|public|meta|scoped|local)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|axiom)\s+"
    r"(?P<name>[^\s:({\[]+)"
)
MEGA_RE = re.compile(r"@\[[^\]]*\bmegatheorem\w*\b")
AXIOM_DECL_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|public\s+|local\s+)*axiom\s+", re.M)
SKIP_NAME_RE = re.compile(r"(?:^_|_aux$|Aux$|_proof_|_eq_\d+$|_match_\d+$)")
SORRY_RE = re.compile(r"\bsorry\b")
SENTENCE_RE = re.compile(r"(?<=[.!?])\s+(?=[A-Z`$(*])")


def strip_comments(text: str) -> str:
    """Remove Lean block comments `/- ... -/` (non-nested approximation) and line comments `-- ...`."""
    out = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def clean_doc(raw: str, max_len: int = 500) -> str:
    text = " ".join(raw.split()).strip()
    return text if len(text) <= max_len else text[: max_len - 1].rstrip() + "…"


def first_paragraph(raw: str, max_len: int = 320) -> str:
    # Skip markdown title lines `# ...` if followed by a paragraph.
    blocks = [b.strip() for b in re.split(r"\n\s*\n", raw.strip()) if b.strip()]
    chosen = ""
    for b in blocks:
        if b.startswith("#") and len(blocks) > 1:
            continue
        chosen = b
        break
    if not chosen and blocks:
        chosen = blocks[0]
    return clean_doc(chosen, max_len=max_len)


def extract_imports(text: str) -> list[str]:
    imports = []
    for line in text.splitlines():
        m = IMPORT_RE.match(line)
        if m:
            imports.append(m.group(1))
    return imports


def is_mathlib_only(imports: list[str]) -> bool:
    return bool(imports) and all(imp.split(".")[0] in STANDARD_IMPORT_ROOTS for imp in imports)


def extract_signature(block_lines: list[str]) -> str:
    """Extract declaration header (binders + `: type`) up to `:=`, `where`, or pattern `|`."""
    joined_lines: list[str] = []
    paren = 0
    bracket = 0
    brace = 0
    seen_decl = False
    for line in block_lines[:24]:
        s = line.rstrip()
        # Strip trailing line comment outside strings (simple heuristic)
        code = re.sub(r"--.*$", "", s)
        if not seen_decl:
            seen_decl = True
        buf: list[str] = []
        i = 0
        done = False
        while i < len(code):
            ch = code[i]
            if ch == "(":
                paren += 1
            elif ch == ")":
                paren = max(0, paren - 1)
            elif ch == "[":
                bracket += 1
            elif ch == "]":
                bracket = max(0, bracket - 1)
            elif ch == "{":
                brace += 1
            elif ch == "}":
                brace = max(0, brace - 1)
            elif paren == 0 and bracket == 0 and brace == 0:
                if code[i : i + 2] == ":=":
                    done = True
                    break
                if re.match(r"\bwhere\b", code[i:]):
                    done = True
                    break
                if i == 0 and code.lstrip().startswith("|"):
                    done = True
                    break
            buf.append(ch)
            i += 1
        joined_lines.append("".join(buf))
        if done:
            break
    header = " ".join(" ".join(joined_lines).split())
    # Drop leading attributes / modifiers / kind / name to leave signature/type
    m = DECL_RE.match(header)
    if m:
        sig = header[m.end() :].strip()
    else:
        sig = header
    if len(sig) > 500:
        sig = sig[:499].rstrip() + "…"
    return sig


def parse_lean_file(
    text: str,
    *,
    repo: str,
    commit: str,
    path: str,
    license_id: str,
    lean_toolchain: str,
    topic: str,
    fetched_at: str,
    require_doc_for_defs: bool = True,
) -> tuple[list[dict], dict]:
    """Parse a Lean file into catalog entries, applying axiom/megatheorem/sorry safety gates.

    Returns `(entries, stats)`.
    """
    stats = {"skipped_file_axiom": 0, "skipped_sorry": 0, "skipped_mega": 0, "skipped_private": 0}
    code_no_comments = strip_comments(text)
    # File-level safety gate: skip any file that declares `axiom` or uses `@[megatheorem*]`,
    # because downstream theorems in the same file may depend on those custom axioms.
    if AXIOM_DECL_RE.search(code_no_comments) or MEGA_RE.search(code_no_comments):
        stats["skipped_file_axiom"] = 1
        return [], stats

    imports = extract_imports(text)
    mathlib_only = is_mathlib_only(imports)
    module = path[:-5].replace("/", ".") if path.endswith(".lean") else path
    mod_doc_m = MODULE_DOC_RE.search(text)
    module_doc = first_paragraph(mod_doc_m.group(1)) if mod_doc_m else ""

    lines = text.splitlines()
    # Map line index (0-based) where a `/-- ... -/` doc comment ends -> its content
    doc_end_line: dict[int, str] = {}
    for m in DOC_RE.finditer(text):
        end_idx = text.count("\n", 0, m.end())
        doc_end_line[end_idx] = m.group(1)

    ns: list[str] = []
    pending_doc: str | None = None
    last_doc_line: int | None = None
    found_decls: list[dict] = []

    for i, line in enumerate(lines):
        if i in doc_end_line:
            pending_doc = doc_end_line[i]
            last_doc_line = i
        ns_m = NS_RE.match(line)
        if ns_m:
            if ns_m.group(1) == "namespace":
                ns.extend(ns_m.group(2).split("."))
            else:
                parts = ns_m.group(2).split(".")
                if ns and parts[-1] == ns[-1]:
                    del ns[-len(parts) :]
            pending_doc = None
            continue
        # Only consider column-0 declarations (not indented local helpers)
        dm = DECL_RE.match(line)
        if not dm:
            stripped = line.strip()
            if (
                stripped
                and not line.startswith((" ", "\t", "/--", "@[", "--"))
                and i != last_doc_line
            ):
                pending_doc = None
            continue
        found_decls.append({
            "line_idx": i,
            "kind": dm.group("kind"),
            "mods": dm.group("mods") or "",
            "raw_name": dm.group("name"),
            "ns": list(ns),
            "doc": pending_doc,
        })
        pending_doc = None

    entries: list[dict] = []
    for idx, d in enumerate(found_decls):
        start = d["line_idx"]
        end = found_decls[idx + 1]["line_idx"] if idx + 1 < len(found_decls) else len(lines)
        block_lines = lines[start:end]
        block_text = "\n".join(block_lines)
        block_code = strip_comments(block_text)

        mods = d["mods"]
        kind = d["kind"]
        raw_name = d["raw_name"]
        if "private" in mods or "local" in mods or "unsafe" in mods:
            stats["skipped_private"] += 1
            continue
        if kind == "axiom":
            stats["skipped_file_axiom"] += 1
            continue
        if MEGA_RE.search(block_code):
            stats["skipped_mega"] += 1
            continue
        if SORRY_RE.search(block_code):
            stats["skipped_sorry"] += 1
            continue
        tail = raw_name.rsplit(".", 1)[-1]
        if SKIP_NAME_RE.search(tail):
            continue
        if kind in ("def", "abbrev", "structure") and require_doc_for_defs and not d["doc"]:
            continue

        if raw_name.startswith("_root_."):
            full_name = raw_name.removeprefix("_root_.")
        elif d["ns"]:
            full_name = ".".join(d["ns"] + [raw_name])
        else:
            full_name = raw_name

        sig = extract_signature(block_lines)
        doc = clean_doc(d["doc"]) if d["doc"] else ""
        line_no = start + 1
        # Unique catalog id combining repo short name + module + declaration
        url = f"https://github.com/{repo}/blob/{commit}/{path}#L{line_no}"
        entries.append({
            "id": f"ext:{repo}:{module}:{full_name}",
            "name": full_name,
            "corpus": "catalog",
            "role": "external_theorem" if kind in ("theorem", "lemma") else "external_definition",
            "status": "external",
            "trust": "unverified",
            "axioms": None,
            "kind": "theorem" if kind == "lemma" else kind,
            "module": module,
            "type": sig,
            "doc": doc,
            "module_doc": module_doc,
            "repo": repo,
            "commit": commit,
            "path": path,
            "line": line_no,
            "url": url,
            "license": license_id,
            "lean_toolchain": lean_toolchain,
            "mathlib_only": mathlib_only,
            "topic": topic,
            "fetched_at": fetched_at,
        })

    return entries, stats


# -- Network fetch helpers ------------------------------------------------------------------------

def gh_api(endpoint: str, raw: bool = False):
    cmd = ["gh", "api"]
    if raw:
        cmd += ["-H", "Accept: application/vnd.github.raw"]
    cmd.append(endpoint)
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=45)
    if proc.returncode != 0:
        raise RuntimeError(f"gh api {endpoint} failed: {proc.stderr.strip()[:250]}")
    return proc.stdout if raw else json.loads(proc.stdout)


def fetch_raw_github(repo: str, commit: str, path: str) -> str:
    url = f"https://raw.githubusercontent.com/{repo}/{commit}/{path}"
    req = urllib.request.Request(url, headers={"User-Agent": "aquifer-external-catalog"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req, timeout=25) as resp:
                return resp.read().decode("utf-8", errors="replace")
        except (urllib.error.URLError, TimeoutError):
            if attempt == 2:
                raise
            time.sleep(1.0 * (attempt + 1))
    raise RuntimeError(f"failed to fetch {url}")


def select_files_for_source(spec: dict, commit: str) -> list[tuple[str, str]]:
    """Return list of `(path, topic)` `.lean` files to fetch for a source spec."""
    repo = spec["repo"]
    out: list[tuple[str, str]] = []
    if "subdirs" in spec:
        for subdir, topic in spec["subdirs"]:
            tree = gh_api(f"repos/{repo}/git/trees/{commit}:{subdir}?recursive=1")
            if tree.get("truncated"):
                print(f"warning: {repo}:{subdir} tree truncated", file=sys.stderr)
            for item in tree.get("tree") or []:
                if item.get("type") == "blob" and item.get("path", "").endswith(".lean"):
                    out.append((f"{subdir}/{item['path']}", topic))
        return out

    tree = gh_api(f"repos/{repo}/git/trees/{commit}?recursive=1")
    if tree.get("truncated"):
        print(f"warning: {repo} tree truncated", file=sys.stderr)
    excludes = tuple(spec.get("exclude_prefixes") or [])
    includes = spec.get("include_prefixes") or []
    for item in tree.get("tree") or []:
        if item.get("type") != "blob":
            continue
        p = item.get("path", "")
        if not p.endswith(".lean") or p.startswith(excludes):
            continue
        for pref, topic in includes:
            if p.startswith(pref):
                out.append((p, topic))
                break
    return out


def sync_source(key: str, spec: dict, fetched_at: str, max_workers: int = 8) -> tuple[list[dict], dict]:
    repo = spec["repo"]
    meta = gh_api(f"repos/{repo}")
    lic = (meta.get("license") or {}).get("spdx_id") or "none"
    if lic not in ALLOWED_LICENSES:
        raise RuntimeError(f"refusing {repo}: license {lic!r} not in {sorted(ALLOWED_LICENSES)}")
    branch = meta.get("default_branch") or "main"
    commit = gh_api(f"repos/{repo}/commits/{branch}")["sha"]
    try:
        tc = fetch_raw_github(repo, commit, "lean-toolchain").strip()
    except Exception:
        tc = "unknown"

    files = select_files_for_source(spec, commit)
    print(f"[{key}] {repo}@{commit[:10]} ({lic}, {tc}): {len(files)} .lean files", file=sys.stderr)

    entries: list[dict] = []
    agg_stats = {"files": len(files), "fetched": 0, "errors": 0,
                 "skipped_file_axiom": 0, "skipped_sorry": 0, "skipped_mega": 0, "skipped_private": 0}

    def worker(path_topic: tuple[str, str]):
        path, topic = path_topic
        txt = fetch_raw_github(repo, commit, path)
        return path, topic, txt

    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(worker, ft) for ft in files]
        for fut in as_completed(futs):
            try:
                path, topic, txt = fut.result()
            except Exception as exc:
                agg_stats["errors"] += 1
                print(f"  [{key}] fetch error: {exc}", file=sys.stderr)
                continue
            agg_stats["fetched"] += 1
            file_entries, st = parse_lean_file(
                txt,
                repo=repo,
                commit=commit,
                path=path,
                license_id=lic,
                lean_toolchain=tc,
                topic=topic,
                fetched_at=fetched_at,
            )
            entries.extend(file_entries)
            for k, v in st.items():
                agg_stats[k] = agg_stats.get(k, 0) + v

    # Deterministic ordering
    entries.sort(key=lambda e: (e["repo"], e["path"], e["line"]))
    agg_stats["entries"] = len(entries)
    agg_stats["mathlib_only_entries"] = sum(1 for e in entries if e["mathlib_only"])
    print(
        f"  [{key}] -> {len(entries)} entries ({agg_stats['mathlib_only_entries']} mathlib_only), "
        f"skipped: axiom_files={agg_stats['skipped_file_axiom']}, sorry={agg_stats['skipped_sorry']}, "
        f"mega={agg_stats['skipped_mega']}, errors={agg_stats['errors']}",
        file=sys.stderr,
    )
    return entries, agg_stats


def main(argv: list[str] | None = None) -> None:
    p = argparse.ArgumentParser(description="Build Aquifer's read-only external lemma catalog (ADR 0033).")
    p.add_argument("--out", default=DEFAULT_OUT, help="Output NDJSON path")
    p.add_argument(
        "--sources",
        default=",".join(SOURCES.keys()),
        help=f"Comma-separated source keys (available: {', '.join(SOURCES.keys())})",
    )
    p.add_argument("--workers", type=int, default=8, help="Concurrent raw file fetches")
    args = p.parse_args(argv)

    selected = [s.strip() for s in args.sources.split(",") if s.strip()]
    for s in selected:
        if s not in SOURCES:
            sys.exit(f"unknown source {s!r}; available: {', '.join(SOURCES.keys())}")

    fetched_at = time.strftime("%Y-%m-%d")
    all_entries: list[dict] = []
    summary: dict[str, dict] = {}
    for key in selected:
        ents, st = sync_source(key, SOURCES[key], fetched_at, max_workers=args.workers)
        all_entries.extend(ents)
        summary[key] = st

    # Deduplicate by catalog id just in case
    seen: set[str] = set()
    deduped: list[dict] = []
    for e in all_entries:
        if e["id"] not in seen:
            seen.add(e["id"])
            deduped.append(e)

    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    tmp = args.out + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        for e in deduped:
            f.write(json.dumps(e, ensure_ascii=False) + "\n")
    os.replace(tmp, args.out)
    print(f"Wrote {args.out}: {len(deduped)} entries across {len(selected)} sources")


if __name__ == "__main__":
    main()
