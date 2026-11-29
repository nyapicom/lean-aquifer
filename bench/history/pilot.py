"""Prepare the fixed historical catalog, validate isolation, and run both conditions."""
import asyncio
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from session import BIN, DATA, HERE, MODULES, PROJECT, ROOT, profile, resident
from aquifer_mcp.verify import verify_file
sys.path.insert(0, str(ROOT / "bench/stage2"))
from run import run_one

HEADER = "\n".join("import " + m for m in MODULES) + "\nopen Set\n"
BINDERS = "∀ {M α β F : Type*} [Bornology M] [SMul M α] [SMul M β] [FunLike F α β] [MulActionHomClass F M α β] {s : Set α} "
GOALS = [BINDERS + "{t : Set α} {f : F}, Absorbs M s t → Absorbs M (f '' s) (f '' t)",
         BINDERS + "{f : F}, Function.Surjective f → Absorbent M s → Absorbent M (f '' s)"]


def lake(*args):
    return subprocess.check_output(["lake", "env", *map(str, args)], cwd=PROJECT, text=True)


async def experiment():
    DATA.mkdir(exist_ok=True)
    t = time.monotonic()
    names = lake("lean", HERE / "Catalog.lean").splitlines()
    keys = []
    for module in MODULES:
        records = [line for line in names if ".".join(json.loads(line)["mod"]) == module]
        (DATA / "names").write_text("\n".join(records) + "\n")
        (DATA / "sources").write_text("")
        lake(BIN.with_name("aquifer-keys"), "-", module, DATA / "names", DATA / "part",
             "--local", DATA / "sources")
        keys.extend(json.loads(line) for line in (DATA / "part").read_text().splitlines())
    assert keys and all("h0" in k for k in keys)
    (DATA / "keys").write_text("".join(json.dumps(k) + "\n" for k in keys))
    (DATA / "lean.sb").write_text(profile(lake("lean", "--print-prefix").strip()))
    setup = round(time.monotonic()-t, 2)
    server = resident()
    try:
        ping = await server.request({"op":"ping"})
        assert ping.get("statements") == len(keys), ping
        future = ROOT / "ingest/work/compfiles/.lake/packages/mathlib/Mathlib/Topology/Bornology/Absorbs.lean"
        assert future.exists()
        probe = HEADER + '#eval IO.FS.readFile ' + json.dumps(str(future)) + '\n'
        blocked = await server.request({"op":"check","file":probe})
        assert blocked.get("ok") and not blocked["passed"] and "permitted" in str(blocked).lower(), blocked
        for goal in GOALS:
            result = await server.request({"op":"check","file":HEADER + "assert_not_exists Absorbs.image Absorbent.image_of_surjective\n#check (" + goal + ")"})
            assert result.get("passed"), result
    finally:
        await server.stop()
    rows = []
    for i, goal in enumerate(GOALS):
        for arm in (["control","aquifer"] if i == 0 else ["aquifer","control"]):
            path = DATA / f"{i}-{arm}.json"
            cfg = {"mcpServers":{"aquifer":{"command":sys.executable,"args":["-I",str(HERE/"session.py"),arm]}}}
            tools = ["mcp__aquifer__"+k for k in (["text","read","check"] + (["search"] if arm=="aquifer" else []))]
            prompt = ("Prove this Lean theorem on the supplied historical Lean 4.36.0-rc2 snapshot. "
                      "You may search and read the two imported modules. Check the complete file and return it in one lean code block.\n"
                      + HEADER + "theorem task : " + goal + " := by\n  sorry")
            if not path.exists():
                rec = run_one({"task":str(i),"statement":goal},arm,"sonnet",8,300,
                              config=cfg,allowed_tools=tools,prompt_override=prompt)
                if (rec.get("mcp_status") or {}).get("aquifer") != "connected" or (
                    rec["result"].get("is_error") and rec["result"].get("subtype") != "error_max_turns"):
                    raise RuntimeError(str(rec["result"].get("result",rec["stderr"]))[:300])
                path.write_text(json.dumps(rec))
            rec = json.loads(path.read_text())
            file = rec["final_file"]
            audit = None
            if file:
                audit = await verify_file(str(PROJECT),str(BIN),file+"\nopen Set in\ntheorem historical_target : "+goal+" := task\n","historical_target")
                if not audit["ok"]:
                    raise RuntimeError(audit)
            result = rec["result"]
            calls = rec["calls"]
            rows.append(dict(task=i+1,arm=arm,wall_seconds=rec["wall_seconds"],file=file,audit=audit,
                             calls=[{k:c.get(k) for k in ("name","input","result_excerpt","check")} for c in calls],
                             usage=result.get("usage"),cost=result.get("total_cost_usd"),model=result.get("modelUsage")))
            print(i+1, arm, bool(audit and audit["passed"]),rec["wall_seconds"],flush=True)
    (HERE/"results.json").write_text(json.dumps(dict(setup_seconds=setup,indexed=len(keys),rows=rows),ensure_ascii=False,indent=2)+"\n")


if __name__ == "__main__":
    asyncio.run(experiment())
