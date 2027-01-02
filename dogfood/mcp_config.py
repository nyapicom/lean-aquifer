"""Write the MCP configuration for proving with Aquifer (skills/aquifer-prove).

Usage: python3 dogfood/mcp_config.py            -> dogfood/mcp.local.json (machine-specific, not committed)
       claude --mcp-config dogfood/mcp.local.json
       python3 dogfood/mcp_config.py --codex [Codex arguments]

The served environment of the stage 2 measurements (Mathlib + Compfiles + formal-conjectures,
natural-language search with the AI-written descriptions and Mathlib's docstrings), with nothing hidden, the usage
instructions on, and attempts kept in dogfood/attempts.sqlite across sessions. With the memo synced
(`python3 dogfood/memo_sync.py`), also the memo as the corpus "memo" and the module `AquiferMemo`.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "bench", "stage2"))
from run import mcp_config  # noqa: E402

cfg = mcp_config("current_nl")
server = cfg["mcpServers"]["aquifer"]
# Core tools only by default (ADR 0024, 0032): `resolve` and `expand` had 0-1 uses across 37
# problems and are kept opt-in via AQUIFER_MCP_TOOLS to save schema tokens every session.
server["env"]["AQUIFER_MCP_TOOLS"] = "search,get,check,verify,attempt_record,attempt_list"
# Mathlib's docstrings in the natural-language search (off in the recorded benchmark conditions)
server["env"]["AQUIFER_NL_MATHLIB"] = "on"
args = server["args"]
args[args.index("--attempts") + 1] = os.path.join(HERE, "attempts.sqlite")
# the memo (dogfood/Memo, synced by memo_sync.py): importable as `AquiferMemo.<File>` and searchable
# as the corpus "memo"; the server reloads when memo_sync.py rewrites the memo files
serve = os.path.join(HERE, "..", "ingest", "work", "serve")
if not os.path.isdir(os.path.join(os.path.dirname(serve), "served")):
    sys.exit("The developer corpus (ingest/work/served) is missing. "
             "For a standalone MCP demo, run 'sh demo.sh' from the repository root. See HUMAN.md.")
if os.path.exists(os.path.join(serve, "memo-keys.ndjson")):
    i = args.index("--modules") + 1
    args[i] += ",AquiferMemo"
    served = args[args.index("--project") + 1]
    j = args.index("--attempts")
    args[j:j] = ["--corpus", "memo", os.path.abspath(os.path.join(serve, "memo-keys.ndjson")),
                 os.path.abspath(os.path.join(serve, "memo-sources.ndjson")), served,
                 "--local", os.path.abspath(os.path.join(serve, "memo-local.ndjson")),
                 # where each memo entry came from (commit, date, model); read again when it changes
                 "--provenance", os.path.abspath(os.path.join(serve, "memo-provenance.ndjson"))]
# formal-conjectures' formal_proof links (ingest/fc/FormalProofs.lean), shown as `external_proof`
proofs = os.path.join(serve, "fc-formal-proofs.ndjson")
if os.path.exists(proofs):
    j = args.index("--attempts")
    args[j:j] = ["--external-proofs", os.path.abspath(proofs)]
# prior art (ADR 0027): the work files here, public repositories by problem
# (ingest/prior_art_sync.py) and cached GitHub code searches, shown by `search(source=…)`
j = args.index("--attempts")
args[j:j] = ["--work-dir", HERE, "--prior-art-cache", os.path.abspath(os.path.join(serve, "prior-art-cache.json"))]
if os.path.exists(os.path.join(serve, "prior-art.ndjson")):
    args[j:j] = ["--prior-art", os.path.abspath(os.path.join(serve, "prior-art.ndjson"))]
# read-only external lemma catalog (ADR 0033, Layer 1)
if os.path.exists(os.path.join(serve, "external-catalog.ndjson")):
    args[j:j] = ["--external-catalog", os.path.abspath(os.path.join(serve, "external-catalog.ndjson"))]
if sys.argv[1:2] == ["--codex"]:
    # Use the installed server environment directly so Codex does not need uv's cache.
    server_dir = os.path.join(os.path.dirname(HERE), "server")
    python = os.path.join(server_dir, ".venv", "bin", "python")
    if not os.path.isfile(python):
        sys.exit("Aquifer's server environment is missing. Run uv sync --directory server.")
    python_args = args[args.index("python") + 1:]
    env = ", ".join(f"{name} = {json.dumps(value)}" for name, value in server["env"].items())
    setting = (
        f"mcp_servers.aquifer = {{ command = {json.dumps(python)}, "
        f"cwd = {json.dumps(server_dir)}, args = {json.dumps(python_args)}, env = {{ {env} }} }}"
    )
    os.execvp("codex", ["codex", "-c", setting, *sys.argv[2:]])

out = os.path.join(HERE, "mcp.local.json")
json.dump(cfg, open(out, "w"), indent=1)
print(out)

# Also write the Antigravity workspace plugin MCP config so plain `agy` auto-connects.
agy_dir = os.path.join(os.path.dirname(HERE), ".agents", "plugins", "aquifer")
if os.path.isdir(agy_dir):
    server_dir = os.path.join(os.path.dirname(HERE), "server")
    venv_py = os.path.join(server_dir, ".venv", "bin", "python")
    if os.path.isfile(venv_py):
        agy_env = dict(server["env"])
        agy_env["PYTHONPATH"] = server_dir
        agy_server = {
            "command": venv_py,
            "args": args[args.index("python") + 1:],
            "env": agy_env,
        }
    else:
        agy_server = server
    agy_out = os.path.join(agy_dir, "mcp_config.json")
    json.dump({"mcpServers": {"aquifer": agy_server}}, open(agy_out, "w"), indent=2)
    print(agy_out)
