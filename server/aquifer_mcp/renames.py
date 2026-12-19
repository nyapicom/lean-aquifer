"""Mathlib's past renames: an old name that the served version no longer has -> its replacements.

A solver remembers names from older Mathlib (`le_or_lt`, `card_insert_of_not_mem`,
`filter_card_add_filter_neg_card_eq_card`); once the deprecated alias is deleted, "Unknown
identifier" and the fuzzy name search lead nowhere near the new name (dogfood/log/
2026-12-03-erdos61-erha89.md friction 5, 8, 10). `ingest/mathlib_renames.py` collects the aliases
from older Mathlib sources into `mathlib-renames.ndjson`, read from the directory of the prior-art
index so that no new server argument (and reconnect) is needed.

Lookups take a name as written in the file, so a bare `card_insert_of_not_mem` under
`open Finset` also matches `Finset.card_insert_of_not_mem`. Candidates are not checked here; the
caller keeps those that exist in the served environment.
"""
import json
import os

FILE = "mathlib-renames.ndjson"


class Renames:
    def __init__(self) -> None:
        self.path: str | None = None
        self._loaded: tuple[float, dict[str, list[dict]], dict[str, list[dict]]] = (0, {}, {})

    def configure(self, index_dir: str | None) -> None:
        p = os.path.join(index_dir, FILE) if index_dir else None
        self.path = p if p and os.path.exists(p) else None

    def _tables(self) -> tuple[dict[str, list[dict]], dict[str, list[dict]]]:
        """Rows by exact and lowercased last component of the old name."""
        if not self.path:
            return {}, {}
        mtime = os.stat(self.path).st_mtime
        if mtime != self._loaded[0]:
            table: dict[str, list[dict]] = {}
            lower_table: dict[str, list[dict]] = {}
            with open(self.path, encoding="utf-8") as f:
                for line in f:
                    if line.startswith("{"):
                        t = json.loads(line)
                        last = t["old"].rsplit(".", 1)[-1]
                        table.setdefault(last, []).append(t)
                        lower_table.setdefault(last.lower(), []).append(t)
            self._loaded = (mtime, table, lower_table)
        return self._loaded[1], self._loaded[2]

    def lookup(self, name: str, depth: int = 3, ignore_case: bool = False) -> list[dict]:
        """Rows whose old name is `name` or ends with `.name` (a name used under `open`), the
        exact ones first, followed through later renames: each row's `new` lists candidates
        for the replacement and, for a replacement renamed again, its own replacements after it."""
        table, lower_table = self._tables()
        name = name.removeprefix("_root_.")
        rows = [t for t in table.get(name.rsplit(".", 1)[-1], [])
                if t["old"] == name or t["old"].endswith("." + name)]
        # a name used under `open` matches by suffix, but an exact old name wins alone
        # (`le_or_lt` also ended `LE.le.le_or_lt`, renamed to `ge_or_lt`)
        if any(t["old"] == name for t in rows):
            rows = [t for t in rows if t["old"] == name]
        if not rows and ignore_case:
            low = name.lower()
            rows = [t for t in lower_table.get(low.rsplit(".", 1)[-1], [])
                    if t["old"].lower() == low or t["old"].lower().endswith("." + low)]
            if any(t["old"].lower() == low for t in rows):
                rows = [t for t in rows if t["old"].lower() == low]
        out = []
        for t in rows[:3]:
            new = list(t["new"])
            if depth > 1:
                for n in t["new"]:
                    for later in self.lookup(n, depth - 1):
                        if later["old"] == n:
                            new += [x for x in later["new"] if x not in new]
            out.append({"old": t["old"], "new": new, "since": t.get("since")})
        return out

    def candidates(self, name: str) -> list[str]:
        out: list[str] = []
        for t in self.lookup(name):
            out += [n for n in t["new"] if n not in out]
        return out


renames = Renames()
