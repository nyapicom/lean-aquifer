#!/bin/sh
# Build the served project of stage 2 (ADR 0010 §1): formal-conjectures ported to Lean v4.36.0 /
# Mathlib fc4f59e577fe, together with Compfiles (which already uses that version).
#
# Usage: ingest/ports/setup-served.sh <work-dir>
#   <work-dir> must contain `compfiles` (built, at v4.36.0) and `formal-conjectures` (a clone at
#   commit ea8e3e19). Creates <work-dir>/served (a git worktree of formal-conjectures) that shares
#   Compfiles' packages (no second copy of Mathlib), applies the port patch, and builds
#   `AquiferServed` (Compfiles + every formal-conjectures module that builds).
set -eu
WORK=$(cd "$1" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$WORK"
git -C formal-conjectures worktree add --detach ../served ea8e3e19
cd served
git apply "$HERE/formal-conjectures-v4.36.patch"
mkdir -p .lake && ln -s ../../compfiles/.lake/packages .lake/packages
python3 -I - <<'EOF'
import json
m = json.load(open('../compfiles/lake-manifest.json'))
m['name'] = 'formal_conjectures'
for p in m['packages']:
    p['inherited'] = p['name'] != 'mathlib'
    if p['name'] == 'mathlib':
        p['scope'] = 'leanprover-community'
m['packages'].insert(0, {"type": "path", "scope": "", "name": "compfiles", "manifestFile": "lake-manifest.json",
                         "inherited": False, "dir": "../compfiles", "configFile": "lakefile.toml"})
json.dump(m, open('lake-manifest.json', 'w'), indent=1)
EOF
# Some files still fail on v4.36 (formal-conjectures-v4.36.failed.txt): build what builds.
lake build FormalConjectures || true
# The aggregate module: Compfiles and every formal-conjectures module that has an .olean.
{
  echo "import Compfiles"
  find .lake/build/lib/lean/FormalConjectures -name '*.olean' ! -name '*.private.olean' ! -name '*.server.olean' |
    sed -e 's|^.lake/build/lib/lean/||' -e 's|\.olean$||' -e 's|/|.|g' |
    python3 -I -c 'import sys
for l in sys.stdin:
    parts = l.strip().split(".")
    print("import " + ".".join(p if p.isidentifier() else "«" + p + "»" for p in parts))'
} > AquiferServed.lean
lake build AquiferServed
