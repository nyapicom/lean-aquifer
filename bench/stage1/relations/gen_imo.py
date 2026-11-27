"""Generate Lean files that try to prove relations between the two formalizations of each IMO
problem in miniF2F and Compfiles (ADR 0007 §3).

Usage: python3 -I gen_imo.py <work-dir> <out-dir>

For each pair, the miniF2F statement is re-elaborated in the Compfiles environment (its newer
Mathlib) as a `Prop`-valued definition, and three attempts are made, each a separate theorem:
  cf_to_mf : Compfiles statement → miniF2F statement
  mf_to_cf : miniF2F statement → Compfiles statement
The definitions of the Compfiles problem file (answers given by `determine`, helper `def`s) may be
unfolded. Every attempt uses the same bounded automation.
"""
import json
import os
import re
import sys

work, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
pairs = json.load(open(os.path.join(work, "exports/imo-pairs.json")))

TACTIC = """by
  intro h
  first
  | exact h
  | (simpa [{unfold}] using h)
  | (simp_all [{unfold}]; done)
  | (grind [{unfold}])
  | (aesop (add norm unfold [{unfold_aesop}]))"""

# Control: the same automation without the hypothesis. If the target is provable on its own, an
# implication into it says nothing about the relation between the two statements.
CONTROL = """by
  first
  | (simp [{unfold}]; done)
  | (grind [{unfold}])
  | (aesop (add norm unfold [{unfold_aesop}]))
  | decide"""

SIMP_EXTRA = ["Set.mem_setOf_eq", "Set.mem_insert_iff", "Set.mem_singleton_iff", "Prod.mk.injEq"]


def mf_prop(path):
    src = open(os.path.join(work, "miniF2F-lean4/MiniF2F", path)).read()
    m = re.search(r"theorem\s+\S+\s*(.*?):=\s*by\s+sorry", src, re.S)
    body = " ".join(m.group(1).split())
    # split binders `(x : T) (h : P) : concl` at the last top-level ` : `
    # the binders/conclusion separator is the first colon outside brackets
    depth, cut = 0, None
    for i, ch in enumerate(body):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0 and body[i + 1:i + 2] != "=":
            cut = i
            break
    binders, concl = body[:cut].strip(), body[cut + 1:].strip()
    return f"∀ {binders}, {concl}" if binders else concl


def cf_info(fname):
    src = open(os.path.join(work, "compfiles/Compfiles", fname)).read()
    ns = re.search(r"^namespace\s+(\S+)", src, re.M).group(1)
    module = "Compfiles." + fname[:-5]
    probs = re.findall(r"^problem\s+([^\s(:{\[]+)", src, re.M)
    defs = re.findall(r"^(?:noncomputable\s+)?(?:determine|def|abbrev)\s+([^\s(:{\[]+)", src, re.M)
    return module, ns, probs, [f"{ns}.{d}" for d in defs]


index = []
for y, p, mfpath, cffile in pairs:
    module, ns, probs, defs = cf_info(cffile)
    name = f"imo_{y}_p{p}"
    mfdef = f"AquiferRel.mf_{name}"
    unfold = ", ".join([mfdef] + defs + SIMP_EXTRA)
    unfold_aesop = ", ".join([mfdef] + defs)
    tac = TACTIC.format(unfold=unfold, unfold_aesop=unfold_aesop)
    ctl = CONTROL.format(unfold=unfold, unfold_aesop=unfold_aesop)
    lines = [f"import {module}", "import Mathlib  -- miniF2F statements assume all of Mathlib", "", "set_option maxHeartbeats 400000", "",
             "namespace AquiferRel", "", "section", "open Real Nat Topology Rat",
             f"def mf_{name} : Prop := {mf_prop(mfpath)}", "end", ""]
    attempts = []
    for prob in probs:
        cf = f"type_of% @{ns}.{prob}"
        for direction, (lhs, rhs) in {"cf_to_mf": (cf, f"mf_{name}"),
                                      "mf_to_cf": (f"mf_{name}", cf)}.items():
            thm = f"{direction}_{name}_{prob}"
            attempts.append({"thm": thm, "direction": direction, "problem": prob})
            lines += [f"theorem {thm} : ({lhs}) → ({rhs}) := {tac}", ""]
    # controls: is either statement provable on its own by the same automation?
    lines += [f"theorem alone_mf_{name} : mf_{name} := {ctl}", ""]
    attempts.append({"thm": f"alone_mf_{name}", "direction": "alone_mf", "problem": None})
    for prob in probs:
        thm = f"alone_cf_{name}_{prob}"
        lines += [f"theorem {thm} : type_of% @{ns}.{prob} := {ctl}", ""]
        attempts.append({"thm": thm, "direction": "alone_cf", "problem": prob})
    lines.append("end AquiferRel")
    path = os.path.join(out, f"Rel_{name}.lean")
    open(path, "w").write("\n".join(lines) + "\n")
    index.append({"pair": [y, p], "file": path, "attempts": attempts})
json.dump(index, open(os.path.join(out, "index.json"), "w"), indent=1)
print(f"{len(index)} files, {sum(len(e['attempts']) for e in index)} attempts")
