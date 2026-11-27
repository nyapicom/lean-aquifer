"""List corpus-local constants (ADR 0006) from the probe's modules.ndjson.

Usage: python3 -I local_constants.py <modules.ndjson> <out.ndjson> <root-component>...

A constant is local when the first component of its module is one of the given roots.
"""
import json
import sys

src, dst, roots = sys.argv[1], sys.argv[2], set(sys.argv[3:])
n = 0
with open(dst, "w") as out:
    for line in open(src):
        d = json.loads(line)
        if d["mod"] and d["mod"][0] in roots:
            out.write(json.dumps(d["n"], ensure_ascii=False) + "\n")
            n += 1
print(f"{n} local constants", file=sys.stderr)
