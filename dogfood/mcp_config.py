"""Write the MCP configuration for proving with Aquifer (skills/aquifer-prove).

Usage: python3 dogfood/mcp_config.py            -> dogfood/mcp.local.json (machine-specific, not committed)
       claude --mcp-config dogfood/mcp.local.json

The served environment of the stage 2 measurements (Mathlib + Compfiles + formal-conjectures,
natural-language search with the AI-written descriptions and Mathlib's docstrings), with nothing hidden, the usage
instructions on, and attempts kept in dogfood/attempts.sqlite across sessions.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "bench", "stage2"))
from run import mcp_config  # noqa: E402

cfg = mcp_config("current_nl")
server = cfg["mcpServers"]["aquifer"]
server["env"]["AQUIFER_MCP_TOOLS"] = "resolve,search,get,expand,check,verify,attempt_record,attempt_list"
# Mathlib's docstrings in the natural-language search (off in the recorded benchmark conditions)
server["env"]["AQUIFER_NL_MATHLIB"] = "on"
args = server["args"]
args[args.index("--attempts") + 1] = os.path.join(HERE, "attempts.sqlite")
out = os.path.join(HERE, "mcp.local.json")
json.dump(cfg, open(out, "w"), indent=1)
print(out)
