#!/bin/sh
# Run from any directory. Do not use the developer's ingest/work environment.
set -eu
cd "$(dirname "$0")"
for cmd in git lake uv; do
    command -v "$cmd" >/dev/null || { echo "Missing $cmd. See README.md (Quickstart)." >&2; exit 1; }
done
uv sync --locked --directory server
(cd lean && lake build aquifer-serve aquifer-keys AquiferDemo)
exec server/.venv/bin/python -I server/demo.py
