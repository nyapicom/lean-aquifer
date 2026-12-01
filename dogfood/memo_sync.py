"""Make the memo (dogfood/Memo/*.lean) importable and searchable (ADR 0016: private recording).

Usage: python3 dogfood/memo_sync.py

1. Links dogfood/Memo into the served project as the Lake library `AquiferMemo`
   (module `AquiferMemo.<File>`), writes its root module and builds it.
2. Writes the memo corpus for the index (ingest/work/serve/memo-*.ndjson): the memo theorems with
   their statement keys, their role ("memo"), and the memo constants as corpus-local.
A running Aquifer MCP server picks the new memo up at its next tool call (it watches the corpus
files); work files then `import AquiferMemo.<File>`.
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WORK = os.path.join(ROOT, "ingest", "work")
SERVED = os.path.join(WORK, "served")
OUT = os.path.join(WORK, "serve")
KEYS_BIN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "aquifer-keys")
LIB = '\n[[lean_lib]]\nname = "AquiferMemo"\n'


def run(cmd: list[str]) -> None:
    print("+", " ".join(cmd), file=sys.stderr)
    subprocess.run(cmd, cwd=SERVED, check=True)


def main() -> None:
    link = os.path.join(SERVED, "AquiferMemo")
    if not os.path.islink(link):
        os.symlink(os.path.join(HERE, "Memo"), link)
    lakefile = os.path.join(SERVED, "lakefile.toml")
    if 'name = "AquiferMemo"' not in open(lakefile).read():
        with open(lakefile, "a") as f:
            f.write(LIB)
    mods = sorted(f[:-5] for f in os.listdir(os.path.join(HERE, "Memo")) if f.endswith(".lean"))
    with open(os.path.join(SERVED, "AquiferMemo.lean"), "w") as f:
        f.write("".join(f"import AquiferMemo.{m}\n" for m in mods))
    run(["lake", "build", "AquiferMemo"])
    names, local = os.path.join(OUT, "memo-names.ndjson"), os.path.join(OUT, "memo-local.ndjson")
    run(["lake", "env", "lean", "--run", os.path.join(HERE, "memo_names.lean"), names, local])
    keys = os.path.join(OUT, "memo-keys.ndjson")
    run(["lake", "env", KEYS_BIN, "-", "AquiferMemo", names, keys + ".tmp", "--l2", "--local", local])
    with open(os.path.join(OUT, "memo-sources.ndjson"), "w") as f:
        for line in open(names):
            if line.strip():
                f.write(json.dumps({"n": json.loads(line)["n"], "role": "memo", "sources": []}) + "\n")
    os.replace(keys + ".tmp", keys)  # last: the server reloads when this file changes
    print(keys)


if __name__ == "__main__":
    main()
