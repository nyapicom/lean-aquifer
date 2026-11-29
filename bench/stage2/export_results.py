"""Copy the records of finished measurement runs into the repository (bench/stage2/results/).

Usage: python3 -I export_results.py <name> [<name> ...]   e.g. imo36 t1 t4 t1-invalid

Copies ingest/work/bench-<name>/*.json (one file per run: the Claude Code result, every tool call
with its input and a result excerpt, the final file; plus summary.json / audit.json) and
ingest/work/bench-<name>.log to results/<name>/. The records are small (a few MB in all) and are
the raw material for reports on stage 2 (ADR 0011); ingest/work/ itself is not version-controlled.
"""
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, "../../ingest/work")


def main() -> None:
    for name in sys.argv[1:]:
        src = os.path.join(WORK, f"bench-{name}")
        dst = os.path.join(HERE, "results", name)
        os.makedirs(dst, exist_ok=True)
        n = 0
        for f in sorted(os.listdir(src)):
            if f.endswith(".json"):
                shutil.copy2(os.path.join(src, f), dst)
                n += 1
        log = os.path.join(WORK, f"bench-{name}.log")
        if os.path.exists(log):
            shutil.copy2(log, os.path.join(dst, "run.log"))
        print(f"{name}: {n} files")


if __name__ == "__main__":
    main()
