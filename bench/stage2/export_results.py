"""Copy the records of finished measurement runs into the repository (bench/stage2/results/).

Usage: python3 -I export_results.py <name> [<name> ...]   e.g. imo36 t1 t4 t1-invalid

Sanitizes ingest/work/bench-<name>/*.json (one file per run: the Claude Code result, every tool call
with its input and a result excerpt, the final file; plus summary.json / audit.json) and
ingest/work/bench-<name>.log to results/<name>/. The records are small (a few MB in all) and are
the raw material for reports on stage 2 (ADR 0011); ingest/work/ itself is not version-controlled.
"""
import json
import os
from pathlib import Path
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../../tools"))
from public_logs import clean_text, public_run
WORK = os.path.join(HERE, "../../ingest/work")


def main() -> None:
    for name in sys.argv[1:]:
        src = os.path.join(WORK, f"bench-{name}")
        dst = os.path.join(HERE, "results", name)
        os.makedirs(dst, exist_ok=True)
        n = 0
        for f in sorted(os.listdir(src)):
            if f.endswith(".json"):
                record = public_run(json.loads(Path(src, f).read_text(encoding="utf-8")))
                Path(dst, f).write_text(json.dumps(record, ensure_ascii=False, indent=1), encoding="utf-8")
                n += 1
        log = os.path.join(WORK, f"bench-{name}.log")
        if os.path.exists(log):
            Path(dst, "run.log").write_text(clean_text(Path(log).read_text(encoding="utf-8")), encoding="utf-8")
        print(f"{name}: {n} files")


if __name__ == "__main__":
    main()
