#!/usr/bin/env bash
# Elaborate every generated relation file in the corpus project; one log per file.
# Usage: run.sh <project-dir> <rel-dir> [parallelism] [timeout-seconds]
set -uo pipefail
PROJ="$(cd "$1" && pwd)"; REL="$(cd "$2" && pwd)"; J="${3:-4}"; T="${4:-300}"
cd "$PROJ"
export T
ls "$REL"/Rel_*.lean | xargs -n 1 -P "$J" sh -c 'timeout "$T" lake env lean "$1" > "$1.log" 2>&1; echo "exit=$?" >> "$1.log"' _
