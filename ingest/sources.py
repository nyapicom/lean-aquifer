"""Attach source identifiers to statements (ADR 0008).

Usage:
  python3 -I sources.py <corpus> <corpus-root> <names.ndjson> <modules.ndjson> <out.ndjson>

<corpus> is one of: formal-conjectures, putnambench, minif2f, compfiles.
<names.ndjson> are the selected statements ({"n", "mod"} per line), <modules.ndjson> is the probe's
list of all constants with their modules (used to resolve `type_of%` references).

Each output line: {"n", "mod", "role", "sources": [{"id", "via"}]}. `role` is "problem" (a statement
of the problem itself), "test" (a sanity check of the formalization) or "auxiliary" (a lemma), from
corpus conventions: Compfiles' `problem` command, formal-conjectures' `@[category …]` attribute;
every statement of miniF2F and PutnamBench is a problem. `via` is
  "name"      — from the file/module name (the primary source),
  "docstring" — from a reference in the file's text,
  "type_of"   — the primary source of a statement the file restates with `type_of%`.
"""
import json
import os
import re
import sys


def comp(c):
    return str(c).strip("«»")


def norm(s):
    return re.sub(r"[^a-z0-9._-]", "", s.lower())


# --- primary sources from module names -------------------------------------------------------

COMPFILES_CONTESTS = {"imo": "imo", "usa": "usamo", "egmo": "egmo", "uk": "uk"}


def primary_compfiles(mod):
    last = comp(mod[-1])
    m = re.fullmatch(r"([A-Za-z]+?)(\d{4})P(\d+)", last)
    if m:
        contest = COMPFILES_CONTESTS.get(m[1].lower(), m[1].lower())
        return f"{contest}:{m[2]}:{int(m[3])}"
    return f"compfiles:{norm(last)}"


def primary_minif2f(mod):
    last = comp(mod[-1])
    m = re.fullmatch(r"(imo|aime|aimeII|amc12a|amc12b|amc12)_(\d{4})_p(\d+)(?:_.*)?", last)
    if m:
        contest = {"aimeII": "aime2"}.get(m[1], m[1])
        return f"{contest}:{m[2]}:{int(m[3])}"
    m = re.fullmatch(r"mathd_(algebra|numbertheory)_(\d+)", last)
    if m:
        return f"math:{m[1]}:{int(m[2])}"
    return f"minif2f:{norm(last)}"


def primary_putnam(mod):
    last = comp(mod[-1])
    m = re.fullmatch(r"putnam_(\d{4})_([ab]\d+)", last)
    return f"putnam:{m[1]}:{m[2]}" if m else f"putnambench:{norm(last)}"


def primary_fc(mod):
    parts = [comp(c) for c in mod[1:]]
    if not parts:
        return None
    d, rest = parts[0], parts[1:]
    if d == "ErdosProblems" and rest and rest[0].isdigit():
        return f"erdos:{int(rest[0])}"
    if d == "OEIS" and rest and rest[0].isdigit():
        return f"oeis:a{int(rest[0]):06d}"
    if d == "GreensOpenProblems" and rest and rest[0].isdigit():
        return f"green:{int(rest[0])}"
    if d == "Arxiv" and rest:
        return f"arxiv:{norm(rest[0])}"
    if d == "Wikipedia" and rest:
        return f"wikipedia:{norm(rest[-1])}"
    if d == "Books" and len(rest) >= 2:
        return f"book:{norm(rest[0])}:{norm(rest[-1])}"
    if d in ("HilbertProblems", "Kourovka", "Mathoverflow", "Millennium", "GreensOpenProblems") and rest:
        return f"{norm(d)}:{norm('.'.join(rest))}"
    return "formal-conjectures:" + norm(".".join(parts))


PRIMARY = {
    "compfiles": primary_compfiles,
    "minif2f": primary_minif2f,
    "putnambench": primary_putnam,
    "formal-conjectures": primary_fc,
}

# --- related sources from the file text ------------------------------------------------------

TEXT_PATTERNS = [
    (re.compile(r"erdosproblems\.com/(?:forum/thread/)?(\d+)"), lambda m: f"erdos:{int(m[1])}"),
    (re.compile(r"Erd(?:ő|ö|o)s\s+(?:[Pp]roblem\s*#?|#)\s*(\d+)"), lambda m: f"erdos:{int(m[1])}"),
    (re.compile(r"oeis\.org/A(\d{6})"), lambda m: f"oeis:a{m[1]}"),
    (re.compile(r"\bOEIS\s+A(\d{6})\b"), lambda m: f"oeis:a{m[1]}"),
    (re.compile(r"arxiv\.org/abs/(\d{4}\.\d{4,5})"), lambda m: f"arxiv:{m[1]}"),
    (re.compile(r"\barXiv:\s*(\d{4}\.\d{4,5})"), lambda m: f"arxiv:{m[1]}"),
    (re.compile(r"International Mathematical Olympiad\s+(\d{4}),?\s+Problem\s+(\d+)"),
     lambda m: f"imo:{m[1]}:{int(m[2])}"),
    (re.compile(r"\bIMO\s+(\d{4}),?\s+(?:Problem\s+|P|Q)(\d+)"), lambda m: f"imo:{m[1]}:{int(m[2])}"),
    (re.compile(r"\bPutnam\s+(\d{4}),?\s+(?:Problem\s+)?([AB])(\d+)"),
     lambda m: f"putnam:{m[1]}:{m[2].lower()}{int(m[3])}"),
]
TYPE_OF = re.compile(r"type_of%\s*@?\(?\s*([A-Za-z_][\w.'«»]*)")


DECL = re.compile(r"(?:^|\n)((?:@\[[^\]]*\]\s*)*)(?:private\s+|protected\s+)?(theorem|lemma|problem)\s+([^\s(:{\[]+)")


def roles_in(corpus, src):
    """Declared name (as written, possibly relative to a namespace) -> role."""
    roles = {}
    for m in DECL.finditer(src):
        attrs, kw, name = m[1], m[2], m[3].strip("«»")
        if corpus in ("minif2f", "putnambench"):
            role = "problem"
        elif corpus == "compfiles":
            role = "problem" if kw == "problem" else "auxiliary"
        else:  # formal-conjectures
            cat = re.search(r"category\s+(\w+)", attrs)
            role = "auxiliary" if not cat else ("test" if cat[1] == "test" else "problem")
        roles[name] = role
    return roles


def module_path(root, mod):
    return os.path.join(root, *[comp(c) for c in mod]) + ".lean"


def main():
    corpus, root, names_path, modules_path, out_path = sys.argv[1:6]
    primary = PRIMARY[corpus]
    # constant name -> module, to resolve `type_of%` references (by suffix)
    by_last = {}
    for line in open(modules_path):
        d = json.loads(line)
        if d["mod"] and d.get("k") == "thm":
            name = ".".join(map(str, d["n"]))
            by_last.setdefault(comp(d["n"][-1]), []).append((name, d["mod"]))
    text_cache = {}
    role_cache = {}

    def role_of(mod, name):
        key = tuple(map(str, mod))
        if key not in role_cache:
            path = module_path(root, mod)
            role_cache[key] = roles_in(corpus, open(path, encoding="utf-8").read()) if os.path.exists(path) else {}
        roles = role_cache[key]
        best = None
        for declared, role in roles.items():  # longest declared name that is a suffix of the full name
            if (name == declared or name.endswith("." + declared)) and (best is None or len(declared) > len(best[0])):
                best = (declared, role)
        if best:
            return best[1]
        return "problem" if corpus in ("minif2f", "putnambench") else "auxiliary"

    def text_sources(mod):
        key = tuple(map(str, mod))
        if key in text_cache:
            return text_cache[key]
        path = module_path(root, mod)
        found = []
        if os.path.exists(path):
            src = open(path, encoding="utf-8").read()
            for pat, mk in TEXT_PATTERNS:
                for m in pat.finditer(src):
                    found.append({"id": mk(m), "via": "docstring"})
            for m in TYPE_OF.finditer(src):
                ref = m[1].strip("«»")
                cands = [(n, md) for n, md in by_last.get(ref.split(".")[-1], [])
                         if n.endswith(ref) and list(map(str, md)) != list(key)]
                if len(cands) == 1:
                    sid = primary(cands[0][1])
                    if sid:
                        found.append({"id": sid, "via": "type_of"})
        uniq = []
        for s in found:
            if s not in uniq:
                uniq.append(s)
        text_cache[key] = uniq
        return uniq

    n_out = 0
    with open(out_path, "w") as out:
        for line in open(names_path):
            d = json.loads(line)
            srcs = []
            p = primary(d["mod"])
            if p:
                srcs.append({"id": p, "via": "name"})
            for s in text_sources(d["mod"]):
                if s["id"] != p and s not in srcs:
                    srcs.append(s)
            role = role_of(d["mod"], ".".join(comp(c) for c in d["n"]))
            out.write(json.dumps({"n": d["n"], "mod": d["mod"], "role": role, "sources": srcs},
                                 ensure_ascii=False) + "\n")
            n_out += 1
    print(f"{n_out} statements", file=sys.stderr)


if __name__ == "__main__":
    main()
