"""Group statements of several corpora by source identifier (ADR 0008) and report.

Usage: python3 -I source_groups.py <corpus>=<sources.ndjson>...
"""
import collections
import json
import sys

FALLBACK = ("compfiles:", "minif2f:", "putnambench:", "formal-conjectures:")
corpora = dict(a.split("=", 1) for a in sys.argv[1:])
by_source = collections.defaultdict(list)  # source id -> [(corpus, name, via)]
for corpus, path in corpora.items():
    total = primary_specific = with_related = 0
    roles = collections.Counter()
    for line in open(path):
        d = json.loads(line)
        total += 1
        name = ".".join(map(str, d["n"]))
        srcs = d["sources"]
        if srcs and srcs[0]["via"] == "name" and not srcs[0]["id"].startswith(FALLBACK):
            primary_specific += 1
        if any(s["via"] != "name" for s in srcs):
            with_related += 1
        roles[d.get("role", "?")] += 1
        if d.get("role", "problem") != "problem":
            continue  # group only statements of problems
        for s in srcs:
            by_source[s["id"]].append((corpus, name, s["via"]))
    print(f"{corpus}: {total} statements; specific primary source: {primary_specific} "
          f"({100 * primary_specific / total:.0f}%); with related sources: {with_related}; roles: {dict(roles)}")

multi = {k: v for k, v in by_source.items() if len({c for c, _, _ in v}) > 1}
print(f"\nsources shared by more than one corpus: {len(multi)}")
kinds = collections.Counter(k.split(":")[0] for k in multi)
print("  by kind:", dict(kinds))
for k, v in sorted(multi.items())[:8]:
    print(f"  {k}: " + "; ".join(f"{c}:{n.split('.')[-1]}({via})" for c, n, via in v[:4]))

# within one corpus: statements from different files that share a source
cross_file = {}
for k, v in by_source.items():
    files = {(c, ".".join(n.split(".")[:-1])) for c, n, via in v}
    if len(v) > 1 and len({c for c, _, _ in v}) == 1 and any(via != "name" for _, _, via in v):
        cross_file[k] = v
print(f"\nsources linking different files within one corpus (via docstring / type_of): {len(cross_file)}")
for k in ["erdos:1135", "erdos:495", "erdos:505", "erdos:830"]:
    if k in by_source:
        print(f"  {k}: " + "; ".join(f"{n}({via})" for c, n, via in by_source[k][:5]))
