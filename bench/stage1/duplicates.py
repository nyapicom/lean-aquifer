"""Group statements by key and report duplicates (aquifer-keys output).

Usage: python3 -I duplicates.py <keys.ndjson> [max-examples] [--field key|a1]

`--field a1` groups by the L1 key (statements whose L1 was skipped fall back to their `a0` key).
"""
import collections
import json
import sys

args = [a for a in sys.argv[1:] if not a.startswith("--")]
field = sys.argv[sys.argv.index("--field") + 1] if "--field" in sys.argv else "key"
args = [a for a in args if a != field]
rows = [json.loads(l) for l in open(args[0])]
limit = int(args[1]) if len(args) > 1 else 20
errors = [r for r in rows if "key" not in r]
rows = [r for r in rows if "key" in r]
keyof = lambda r: r.get(field) or r["key"]
by_key = collections.defaultdict(list)
for r in rows:
    by_key[keyof(r)].append(r)
groups = [g for g in by_key.values() if len(g) > 1]
in_groups = sum(len(g) for g in groups)
name = lambda r: ".".join(map(str, r["n"]))
module = lambda r: ".".join(map(str, r["mod"]))
cross = [g for g in groups if len({module(r) for r in g}) > 1]

print(f"key: {field}; statements: {len(rows)} (errors: {len(errors)})")
print(f"distinct keys: {len(by_key)}")
print(f"duplicate groups: {len(groups)} (across modules: {len(cross)}, within one module: {len(groups) - len(cross)})")
print(f"statements in duplicate groups: {in_groups}; redundant copies: {in_groups - len(groups)} "
      f"({100 * (in_groups - len(groups)) / max(1, len(rows)):.2f}%)")
print(f"group sizes: {sorted(collections.Counter(len(g) for g in groups).items())}")
print()
for g in sorted(groups, key=lambda g: (-len(g), name(g[0])))[:limit]:
    print(" ", " = ".join(f"{name(r)} [{module(r)}]" for r in g))
