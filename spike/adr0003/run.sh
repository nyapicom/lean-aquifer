#!/usr/bin/env bash
# ADR 0003 spike: export → probe → replay → compare, for one corpus.
#
# Usage: run.sh <corpus-dir> <root-module> <module-prefix> <out-dir> [sample-size]
#   e.g. run.sh ingest/work/formal-conjectures FormalConjectures FormalConjectures ingest/work/exports/fc 300
#
# Prerequisites: the corpus is built (`lake build <root-module>`); lean4export (with
# lean4export-aquifer.patch applied) and probe/ are built with the corpus toolchain;
# replay is built with the latest toolchain.
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
CORPUS="$(cd "$1" && pwd)"; ROOT="$2"; PREFIX="$3"; OUT="$4"; N="${5:-300}"
mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"
EXPORTER="${EXPORTER:-$CORPUS/../lean4export/.lake/build/bin/lean4export}"  # override with EXPORTER=...
PROBE="${PROBE:-$HERE/probe/.lake/build/bin/probe}"  # override with PROBE=... (per toolchain)
REPLAY="$HERE/.lake/build/bin/replay"
TIME=(/usr/bin/time -l)

step() { echo; echo "== $*"; }
mem()  { grep -E "real|maximum resident" "$1" | sed 's/^ */  /'; }

cd "$CORPUS"
# Some corpora have no root module (e.g. formal-conjectures builds `FormalConjectures.+` by glob).
# Then pass every module under the prefix directory.
if [[ -f "$CORPUS/$ROOT.lean" ]]; then
  MODS=("$ROOT")
else
  MODS=()
  while IFS= read -r f; do
    # quote every component («664»): module names may have purely numeric components
    m="${f#./}"; m="${m%.lean}"; m="«${m//\//»/«}»"; MODS+=("${m//»\/«/».«}")
  done < <(find "./${PREFIX//.//}" -name '*.lean' | LC_ALL=C sort)
fi
echo "modules: ${#MODS[@]}"

# Steps 2–4 are skipped when their outputs already exist (they do not depend on the export).
have() { [[ -s "$OUT/$1" ]] && echo "  (reusing existing $1)"; }

step "1. export without proofs (${#MODS[@]} modules)"
"${TIME[@]}" lake env "$EXPORTER" "${MODS[@]}" --omit-proofs --all-constants --export-unsafe > "$OUT/export.ndjson" 2> "$OUT/export.time"
mem "$OUT/export.time"; ls -la "$OUT/export.ndjson" | awk '{print "  size:", $5}'

step "2. probe (sidecar + modules)"
if ! have sidecar.ndjson; then
"${TIME[@]}" lake env "$PROBE" "${MODS[@]}" --sidecar "$OUT/sidecar.ndjson" --modules "$OUT/modules.ndjson" \
  > /dev/null 2> "$OUT/probe.time"
mem "$OUT/probe.time"
fi
wc -l "$OUT/sidecar.ndjson" "$OUT/modules.ndjson" | sed 's/^/  /'

step "3. sample $N theorems under $PREFIX.*"
have names.ndjson || python3 -I - "$OUT/modules.ndjson" "$PREFIX" "$N" "$OUT/names.ndjson" <<'EOF'
import json, sys
src, prefix, n, dst = sys.argv[1], sys.argv[2].split('.'), int(sys.argv[3]), sys.argv[4]
names = []
for line in open(src):
    d = json.loads(line)
    if d.get('k') != 'thm' or not d['mod'] or d['mod'][:len(prefix)] != prefix:
        continue
    # skip auxiliary/internal declarations (Q-ID-4 is still open; this is a spike heuristic)
    if any(isinstance(c, int) or c.startswith('_') for c in d['n']):
        continue
    names.append(d['n'])
names.sort(key=lambda x: json.dumps(x))
step = max(1, len(names) // n)
sample = names[::step][:n]
with open(dst, 'w') as f:
    for x in sample:
        f.write(json.dumps(x, ensure_ascii=False) + '\n')
print(f"  {len(names)} candidate theorems, sampled {len(sample)}")
EOF

step "4. normcheck in the original environment"
if ! have norm.old.ndjson; then
"${TIME[@]}" lake env "$PROBE" "${MODS[@]}" --normcheck "$OUT/names.ndjson" "$OUT/norm.old.ndjson" \
  > /dev/null 2> "$OUT/normold.time"
mem "$OUT/normold.time"
fi

cd "$OUT"
step "5a. replay build (stream export → kernel env, restore sidecar, write .olean) in the latest Lean"
"${TIME[@]}" "$REPLAY" build export.ndjson env --sidecar sidecar.ndjson > build.log 2> build.time
grep -vE "^\s+[0-9]+ +\S" build.log | sed 's/^/  /' | head -30
mem build.time; ls -la env/AquiferReplay.olean | awk '{print "  olean size:", $5}'

step "5b. replay load (import .olean) + normcheck"
"${TIME[@]}" "$REPLAY" load env --normcheck names.ndjson norm.new.ndjson > load.log 2> load.time
sed 's/^/  /' load.log
mem load.time

step "6. compare"
python3 -I "$HERE/compare.py" norm.old.ndjson norm.new.ndjson 20 | tee compare.txt
