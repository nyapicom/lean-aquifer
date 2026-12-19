import json
import os
import tempfile
import unittest
from unittest.mock import patch

from aquifer_mcp import prior_art as pa

HEADER = """/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/50.lean, Apache-2.0),
`Erdos50.erdos_50_singular`, restated here so that it can be proved.
(log: dogfood/log/2026-12-03-erdos50-singular.md).
-/
import Mathlib
-- a comment mentioning sorry does not count
theorem erdos_50_singular : True := trivial
"""

PLAN_HEADER = """/-
Statement from formal-conjectures, 83.lean: `Erdos83.erdos_83.variants.ahlswede_khachatrian`.

Proof plan: push points down (`exists_push`), then `Classical.choice`.
-/
theorem x : True := trivial
"""

TAIL_HEADER = """/-
Statements from formal-conjectures (36.lean): `minimum_overlap.variants.upper.haugland_2022`
and `AquiferMemo.Overlap` (memo).
-/
theorem x : True := by sorry
"""


FILE_89 = """/-!
# Erdős Problem 89

*References:*
- [erdosproblems.com/89](https://www.erdosproblems.com/89)
- [Er46] Erdős, Paul. On sets of distances of $n$ points. Amer. Math. Monthly
  53 (1946), 248--250.
- [GuKa15] Guth, Larry and Katz, Nets Hawk. On the Erdős distinct distances
  problem in the plane. Ann. of Math. (2) 181 (2015), 155--190.
- [Mo52] Moser, Leo. On the different distances determined by $n$ points.
  Amer. Math. Monthly 59 (1952), 85--91.
- W. Sawin, [*An explicit lower bound for the unit distance problem*](https://arxiv.org/abs/2605.20579)
-/

namespace Erdos89

/--
The square grid construction, going back to Erdős and Moser, shows that
$\\frac{n}{\\sqrt{\\log n}}$ is the correct order.
-/
@[category research solved, AMS 52]
theorem erdos_89.variants.grid_upper_bound : True := by
  sorry
"""


class PriorArtTests(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.work = os.path.join(self.tmp.name, "dogfood")
        os.makedirs(self.work)
        for name, text in [("Erdos50Singular.lean", HEADER), ("Haugland.lean", TAIL_HEADER),
                           ("Imo.lean", "/-\nStatement from Compfiles, `theorem`\n-/\n"), ("AK.lean", PLAN_HEADER)]:
            with open(os.path.join(self.work, name), "w") as f:
                f.write(text)
        self.p = pa.PriorArt()
        self.p.work_dir = self.work
        self.p.cache_path = os.path.join(self.tmp.name, "cache.json")
        self.p.live = True
        self.p.index_path = os.path.join(self.tmp.name, "index.ndjson")

        async def no_palomar(q):  # no network in the tests
            return []
        self.p._palomar_query = no_palomar
        with open(self.p.index_path, "w") as f:
            f.write(json.dumps({"problem": "erdos:43", "repo": "plby/lean-proofs", "license": "none",
                                "path": "src/latest/ErdosProblems/Erdos43.lean", "url": "u"}) + "\n")

    def tearDown(self):
        self.tmp.cleanup()

    def test_work_files_by_full_name_and_tail(self):
        w = self.p.work_proof("Erdos50.erdos_50_singular")
        self.assertEqual(w, {"file": "dogfood/Erdos50Singular.lean", "sorry_free": True,
                             "log": "dogfood/log/2026-12-03-erdos50-singular.md"})
        self.assertEqual(self.p.work_proof("Erdos36.minimum_overlap.variants.upper.haugland_2022")["sorry_free"], False)
        self.assertIsNone(self.p.work_proof("Erdos50.erdos_50"))
        self.assertIsNone(self.p.work_proof("AquiferMemo.Overlap"))
        self.assertIsNone(self.p.work_proof("Foo.theorem"))  # not a formal-conjectures header
        # Files with `import` before `/-! ... -/` register their target via `type_of%`
        with open(os.path.join(self.work, "Erdos329Lower.lean"), "w") as f:
            f.write("import FormalConjectures.ErdosProblems.«329»\n/-! Erdős 329 -/\n"
                    "theorem erdos_329_lower_bound : True := trivial\n"
                    "example : type_of% @Erdos329.erdos_329.variants.lower_bound := erdos_329_lower_bound\n")
        self.assertEqual(self.p.work_proof("Erdos329.erdos_329.variants.lower_bound"),
                         {"file": "dogfood/Erdos329Lower.lean", "sorry_free": True})
        # Typed signature backticks (`Erdos91.erdos_91.variants.five : UniqueMinimizer 5`) in the header
        with open(os.path.join(self.work, "Erdos91Five.lean"), "w") as f:
            f.write("/-\nStatement from formal-conjectures, FormalConjectures/ErdosProblems/91.lean:\n"
                    "`Erdos91.erdos_91.variants.five : UniqueMinimizer 5` — for `n = 5`, achieving\n"
                    "`minimalDistinctDistances ℝ² 5 = 2` and `some_helper x = 1`.\n-/\n"
                    "theorem erdos_91_five : True := trivial\n")
        self.assertEqual(self.p.work_proof("Erdos91.erdos_91.variants.five"),
                         {"file": "dogfood/Erdos91Five.lean", "sorry_free": True})
        self.assertIsNone(self.p.work_proof("Foo.some_helper"))
        # Files with `import FormalConjectures.ErdosProblems.«N»` and `/-! Erdős N `variants.X` ... -/`
        # without `type_of%` (e.g. Erdos156Ruzsa.lean, Erdos158IsSidon.lean)
        with open(os.path.join(self.work, "Erdos156Ruzsa.lean"), "w") as f:
            f.write("import FormalConjectures.ErdosProblems.«156»\nimport AquiferMemo.Sidon\n\n"
                    "/-!\nErdős 156 `variants.ruzsa_upper_bound`: Ruzsa's theorem,\n"
                    "`(fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[atTop] ...`.\n"
                    "-/\n\ntheorem erdos_156_ruzsa_upper_bound : True := trivial\n")
        self.assertEqual(self.p.work_proof("Erdos156.erdos_156.variants.ruzsa_upper_bound"),
                         {"file": "dogfood/Erdos156Ruzsa.lean", "sorry_free": True})
        # Problem-qualified, so `variants.ruzsa_upper_bound` does not collide across problems
        self.assertIsNone(self.p.work_proof("Erdos999.erdos_999.variants.ruzsa_upper_bound"))
        self.assertIsNone(self.p.work_proof("Filter.atTop"))
        # Files with a leading `/- ... -/` header (not `/-!`) + `import FormalConjectures.ErdosProblems.«N»`
        # and a primed backticked name like `` `variants.isSidon'` `` (Erdos158IsSidonLog.lean)
        with open(os.path.join(self.work, "Erdos158IsSidonLog.lean"), "w") as f:
            f.write("/-\nErdős Problem 158 (`variants.isSidon'`):\nFor every infinite Sidon set.\n-/\n"
                    "import Mathlib\nimport FormalConjectures.ErdosProblems.«158»\n\n"
                    "theorem erdos_158_isSidon' : True := trivial\n")
        self.assertEqual(self.p.work_proof("Erdos158.erdos_158.variants.isSidon'"),
                         {"file": "dogfood/Erdos158IsSidonLog.lean", "sorry_free": True})
        self.assertIsNone(self.p.work_proof("Erdos999.erdos_999.variants.isSidon'"))

    def test_proof_plan_names_are_not_statements(self):
        # AK friction 10: `Vector.exists_push` got this work file as its `work_proof`
        self.assertIsNone(self.p.work_proof("Vector.exists_push"))
        self.assertIsNone(self.p.work_proof("Classical.choice"))
        self.assertEqual(self.p.work_proof("Erdos83.erdos_83.variants.ahlswede_khachatrian")["file"],
                         "dogfood/AK.lean")

    def test_repos_by_problem(self):
        self.assertEqual(self.p.repos("erdos:43"), [{"repo": "plby/lean-proofs", "license": "none", "url": "u"}])
        self.assertEqual(self.p.repos("erdos:44"), [])

    async def test_code_search_keeps_whole_names_and_caches(self):
        calls = []

        class Proc:
            returncode = 0

            def __init__(self, q):
                self.q = q

            async def communicate(self):
                return json.dumps([
                    {"repository": {"nameWithOwner": "google-deepmind/formal-conjectures"}, "path": "50.lean",
                     "textMatches": [{"fragment": "theorem erdos_50 :"}]},
                    {"repository": {"nameWithOwner": "a/b"}, "path": "P.lean",
                     "textMatches": [{"fragment": "theorem erdos_50 :"}]},
                    {"repository": {"nameWithOwner": "c/d"}, "path": "Q.lean",
                     "textMatches": [{"fragment": "theorem erdos_500 :"}]}]).encode(), b""

        async def fake_exec(*args, **kw):
            calls.append(args[3])
            return Proc(args[3])

        with patch.object(pa, "prior_art", self.p), \
                patch("asyncio.create_subprocess_exec", fake_exec):
            r = await pa.attach({"ok": True, "statements": [{"name": "Erdos50.erdos_50"}]}, "erdos:50")
            self.assertEqual(r["statements"][0]["public_proofs"], {"a/b": ["P.lean"]})
            self.assertIn("code_search", r["prior_art"])
            await pa.attach({"ok": True, "statements": [{"name": "Erdos50.erdos_50"}]}, "erdos:50")
        self.assertEqual(calls, ["erdos_50"])  # the second call used the cache

    async def test_local_imports_of_indexed_proofs(self):
        """2026-12-16-erdos83-ak.md friction 2: the AK tools were in a module plby's proof imports."""
        files = {
            "src/latest/ErdosProblems/Erdos83.lean":
                "/- v4.33 -/\nimport Mathlib\nimport ErdosProblems.Erdos83.DualLayers\n",
            "src/latest/ErdosProblems/Erdos83/DualLayers.lean":
                "import Mathlib\n/-!\n# Dual layers\nAhlswede–Khachatrian prefix invariance.\n\nMore.\n-/\n"}
        fetched = []

        async def fetch(repo, path, ref=None):
            fetched.append(path)
            return files.get(path)

        rows = [{"repo": "plby/lean-proofs",
                 "url": "https://github.com/plby/lean-proofs/blob/HEAD/src/latest/ErdosProblems/Erdos83.lean"}]
        with patch.object(self.p, "_fetch", fetch):
            self.assertEqual(await self.p.local_imports(rows), [])
            await self.p.local_imports([dict(r) for r in rows])
        self.assertEqual(rows[0]["local_imports"], [{
            "module": "ErdosProblems.Erdos83.DualLayers",
            "url": "https://github.com/plby/lean-proofs/blob/HEAD/src/latest/ErdosProblems/Erdos83/DualLayers.lean",
            "doc": "# Dual layers Ahlswede–Khachatrian prefix invariance."}])
        self.assertEqual(len(fetched), 2)  # the second call used the cache

    async def test_short_source_search_reads_no_local_imports(self):
        """ADR 0031 decision 2: the short form names the repositories only."""
        calls = []

        async def local_imports(rows, terms=None):
            calls.append(rows)
            return []

        async def no_search(names):
            return {}, [], None
        with patch.object(pa, "prior_art", self.p), patch.object(self.p, "local_imports", local_imports), \
                patch.object(self.p, "code_search", no_search):
            short = await pa.attach({"ok": True, "statements": [{"name": "Erdos43.erdos_43"}]}, "erdos:43", False)
            full = await pa.attach({"ok": True, "statements": [{"name": "Erdos43.erdos_43"}]}, "erdos:43")
        self.assertEqual(len(calls), 1)
        self.assertEqual(short["prior_art"]["repos"][0]["repo"], "plby/lean-proofs")
        self.assertEqual(full["prior_art"]["repos"][0]["repo"], "plby/lean-proofs")

    async def test_code_search_by_authors(self):
        """2026-12-16-erdos83-ak.md friction 1: the proof was named after Ahlswede and Khachatrian."""
        calls = []

        class Proc:
            returncode = 0

            def __init__(self, q):
                self.q = q

            async def communicate(self):
                rows = [] if self.q != "AhlswedeKhachatrian" else [
                    {"repository": {"nameWithOwner": "joshlf/pnp"},
                     "path": "PNP/AhlswedeKhachatrian97CompleteIntersect.lean",
                     "textMatches": [{"fragment": "In `google-deepmind/formal-papers`"}]},
                    {"repository": {"nameWithOwner": "g/p"}, "path": "Wilson.lean",
                     "textMatches": [{"fragment": "section AhlswedeKhachatrianDecidable"}]},
                    {"repository": {"nameWithOwner": "x/y"}, "path": "notes.tex",
                     "textMatches": [{"fragment": "AhlswedeKhachatrian"}]}]
                return json.dumps(rows).encode(), b""

        async def fake_exec(*args, **kw):
            calls.append(args)
            return Proc(args[3])

        doc = "The complete intersection theorem of Ahlswede and Khachatrian [AhKh97]: for $2\\leq t$"
        with patch.object(pa, "prior_art", self.p), patch("asyncio.create_subprocess_exec", fake_exec):
            r = await pa.attach({"ok": True, "statements": [
                {"name": "Erdos83.erdos_83.variants.ahlswede_khachatrian", "doc": doc}]}, "erdos:83")
        s = r["statements"][0]
        self.assertNotIn("public_proofs", s)
        self.assertEqual(s["public_proofs_by_authors"], {"AhlswedeKhachatrian": {
            "joshlf/pnp": ["PNP/AhlswedeKhachatrian97CompleteIntersect.lean"], "g/p": ["Wilson.lean"]}})
        self.assertTrue(all("--language" not in a for a in calls))
        self.assertEqual(pa.aliases("By the Erdős–Ko–Rado theorem"), ["ErdosKoRado"])

    async def test_code_search_retries_rate_limit(self):
        # erdos70 friction 2: HTTP 429 came back as the answer; asking again passed
        answers = ["gh search code failed: HTTP 429: API rate limit exceeded", {"a/b": ["P.lean"]}]
        waits = []

        async def fake_gh(q):
            return answers.pop(0)

        async def fake_sleep(t):
            waits.append(t)

        async def no_rate():
            return None

        with patch.object(self.p, "_gh", fake_gh), patch("asyncio.sleep", fake_sleep), \
                patch.object(self.p, "_rate", no_rate):
            hits, errors, _ = await self.p.code_search(["Erdos70.erdos_70"])
        self.assertEqual(hits, {"Erdos70.erdos_70": {"a/b": ["P.lean"]}})
        self.assertEqual(errors, [])
        self.assertEqual(waits, [pa.RETRY_WAITS[0]])

        async def always_429(q):
            return "gh search code failed: HTTP 429"

        with patch.object(self.p, "_gh", always_429), patch("asyncio.sleep", fake_sleep), \
                patch.object(self.p, "_rate", no_rate):
            hits, errors, _ = await self.p.code_search(["Erdos71.erdos_71"])
        self.assertEqual(hits, {})
        self.assertEqual(len(errors), 1)
        self.assertIn("ask again in a minute", errors[0])
        self.assertNotIn("failed", errors[0])

    async def test_code_search_waits_for_quota_reset(self):
        # erdos78 friction 1: the quota of 10 a minute was spent by the previous problem, and the
        # 3 s / 10 s retries were too short; wait for the reset GitHub reports
        answers = ["gh search code failed: HTTP 429: API rate limit exceeded", {"a/b": ["P.lean"]}]
        waits = []

        async def fake_gh(q):
            return answers.pop(0)

        async def fake_sleep(t):
            waits.append(t)

        async def spent():
            return 0, pa.time.time() + 40

        with patch.object(self.p, "_gh", fake_gh), patch("asyncio.sleep", fake_sleep), \
                patch.object(self.p, "_rate", spent):
            hits, errors, _ = await self.p.code_search(["Erdos78.erdos_78"])
        self.assertEqual(hits, {"Erdos78.erdos_78": {"a/b": ["P.lean"]}})
        self.assertEqual(errors, [])
        self.assertEqual(len(waits), 1)
        self.assertTrue(39 <= waits[0] <= 42)

    async def test_upstream_formal_proof_after_the_served_version(self):
        # erdos81 Finish friction 1: upstream main linked a Palomar entry the served version lacked
        text = """/-- Chen, Erdős, and Ordman. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-29-000006"]
theorem erdos_81.variants.split :
    ∃ C : ℝ, True := by
  sorry

@[category research open, AMS 5]
theorem erdos_81 : True := by
  sorry
"""
        fetched = []

        async def fetch(path):
            fetched.append(path)
            return text

        async def no_search(names):
            return {}, [], None

        with patch.object(pa, "prior_art", self.p), patch.object(self.p, "_fetch_upstream", fetch), \
                patch.object(self.p, "code_search", no_search):
            stmts = [{"name": "Erdos81.erdos_81", "module": "FormalConjectures.ErdosProblems.«81»"},
                     {"name": "Erdos81.erdos_81.variants.split", "module": "FormalConjectures.ErdosProblems.«81»"}]
            r = await pa.attach({"ok": True, "statements": stmts}, "erdos:81")
            await pa.attach({"ok": True, "statements": stmts}, "erdos:81")
        self.assertNotIn("upstream_formal_proof", r["statements"][0])
        self.assertEqual(r["statements"][1]["upstream_formal_proof"],
                         [{"using": "lean4", "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-29-000006"}])
        self.assertIn("upstream", r["prior_art"])
        self.assertEqual(fetched, ["FormalConjectures/ErdosProblems/81.lean"])  # cached

    async def test_palomar_entries_naming_the_problem(self):
        # erdos81 Finish friction 1 (registered as `ErdosPaperIII.theorem_1_1`), erdos82 投稿 (2143
        # entries scanned by hand)
        def entry(id_, title, names, abstract=""):
            return {"id": id_, "version": 1, "title": title, "abstract": abstract,
                    "formalization": {"theorem_names": names}, "source": {"repository": "a/b"},
                    "trust": {"level": "high"}}
        entries = [entry("PALOMAR-2026-10-29-000006", "Linear-error clique partitions of split graphs",
                         ["ErdosPaperIII.theorem_1_1"], "(Erdős #81 series, Paper III)"),
                   entry("PALOMAR-2026-12-14-000071", "Bundle I", ["Erdos81.erdos_81.variants.split"]),
                   entry("PALOMAR-2026-12-14-000060", "Harmonic numbers", ["Erdos291.x"], "Erdős #291"),
                   entry("PALOMAR-2026-11-28-000069", "Erdős Problem 1033: an 81-vertex graph", ["E.x"])]
        queries = []

        async def query(q):
            queries.append(q)
            return entries

        async def no_search(names):
            return {}, [], None

        async def no_upstream(modules):
            return {}, None, []

        self.p._palomar_query = query
        with patch.object(pa, "prior_art", self.p), patch.object(self.p, "code_search", no_search), \
                patch.object(self.p, "upstream", no_upstream):
            stmts = [{"name": "Erdos81.erdos_81.variants.split"}, {"name": "Erdos81.erdos_81"}]
            r = await pa.attach({"ok": True, "statements": stmts}, "erdos:81")
            await pa.attach({"ok": True, "statements": stmts}, "erdos:81")
        ids = [e["id"] for e in r["prior_art"]["palomar"]["entries"]]
        self.assertEqual(ids, ["PALOMAR-2026-10-29-000006", "PALOMAR-2026-12-14-000071"])
        self.assertEqual(r["statements"][0]["palomar"],
                         [{"url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000071&version=1",
                           "theorem": "Erdos81.erdos_81.variants.split"}])
        self.assertNotIn("palomar", r["statements"][1])
        self.assertEqual(len(queries), 2)  # cached

    async def test_open_upstream_prs_and_linked_proof_files(self):
        """2026-12-16-erdos89-grid.md friction P1: an open PR (#9504) linked a bridge to
        formal-papers' `Nat.exists_sumTwoSqCount_le`, stated under other names; both were found
        by hand in Finish."""
        patch_text = """@@ -52,6 +52,8 @@ theorem erdos_89 :
   sorry
 
-@[category research solved, AMS 52]
+@[category research solved, AMS 52, formal_proof using lean4 at
+  "https://github.com/s/B/blob/abc/proofs/E89/Bridge.lean#L186"]
 theorem erdos_89.variants.grid_upper_bound :
"""
        bridge = ("import PaperLib.NumberTheory.SumTwoSquares.LandauSieve\nimport Mathlib\n/-!\n# Bridge\n\n"
                  "via `Nat.exists_sumTwoSqCount_le`\n-/\ntheorem t : True := trivial\n")
        files = {("s/B", "proofs/E89/Bridge.lean", "abc"): bridge,
                 ("s/B", "proofs/E89/lake-manifest.json", "abc"): json.dumps({"packages": [
                     {"name": "PaperLib", "url": "https://github.com/google-deepmind/formal-papers.git",
                      "rev": "73c", "inherited": False},
                     {"name": "mathlib", "url": "https://github.com/leanprover-community/mathlib4",
                      "inherited": True}]}),
                 ("google-deepmind/formal-papers", "PaperLib/NumberTheory/SumTwoSquares/LandauSieve.lean", "73c"):
                     "module\n/-!\n# Landau Counting Bounds\n\nMore.\n-/\n" + "x\n" * 1000}
        searched, fetched = [], []

        async def cands(q):
            searched.append(q)
            return [{"number": 9504, "title": "feat(ErdosProblems/89): link", "url": "u9504",
                     "createdAt": "2026-12-07T04:53:30Z"},
                    {"number": 9500, "title": "feat(ErdosProblems/441): link", "url": "u9500",
                     "createdAt": "2026-12-07T00:00:00Z"}]

        async def pr_files(n):
            return [{"filename": "FormalConjectures/ErdosProblems/89.lean", "patch": patch_text}] if n == 9504 \
                else [{"filename": "FormalConjectures/ErdosProblems/441.lean", "patch": ""}]

        async def fetch(repo, path, ref=None):
            fetched.append(path)
            return files.get((repo, path, ref))

        async def no_search(names):
            return {}, [], None

        async def no_upstream(modules):
            return {}, None, []

        stmts = lambda: [{"name": "Erdos89.erdos_89.variants.grid_upper_bound",  # noqa: E731
                          "module": "FormalConjectures.ErdosProblems.«89»"},
                         {"name": "Erdos89.erdos_89", "module": "FormalConjectures.ErdosProblems.«89»"}]
        with patch.object(pa, "prior_art", self.p), patch.object(self.p, "code_search", no_search), \
                patch.object(self.p, "upstream", no_upstream), patch.object(self.p, "_pr_candidates", cands), \
                patch.object(self.p, "_pr_files", pr_files), patch.object(self.p, "_fetch", fetch):
            short = await pa.attach({"ok": True, "statements": stmts()}, "erdos:89", False)
            self.assertNotIn("proof_files", short["prior_art"])
            n = len(fetched)
            r = await pa.attach({"ok": True, "statements": stmts()}, "erdos:89")
            await pa.attach({"ok": True, "statements": stmts()}, "erdos:89")
        self.assertEqual(searched, ["ErdosProblems/89"])  # cached for a day
        self.assertEqual(n, 0)  # the short form reads no proof files
        # cached: a file at a commit does not change; LandauSieve is looked for on the default branch once
        self.assertEqual(len(fetched), 4)
        s = r["statements"][0]
        self.assertEqual(s["upstream_pr"], [{"pr": 9504, "using": "lean4",
                                             "url": "https://github.com/s/B/blob/abc/proofs/E89/Bridge.lean#L186"}])
        self.assertNotIn("upstream_pr", r["statements"][1])
        self.assertEqual([p["number"] for p in r["prior_art"]["upstream_prs"]], [9504])
        self.assertEqual(r["prior_art"]["upstream_prs"][0]["links"], ["erdos_89.variants.grid_upper_bound"])
        f = r["prior_art"]["proof_files"]["https://github.com/s/B/blob/abc/proofs/E89/Bridge.lean"]
        self.assertEqual(f["lines"], 8)
        self.assertIn("Nat.exists_sumTwoSqCount_le", f["doc"])
        self.assertEqual(f["packages"], ["https://github.com/google-deepmind/formal-papers.git"])
        self.assertEqual(f["imports"], [{
            "module": "PaperLib.NumberTheory.SumTwoSquares.LandauSieve",
            "url": "https://github.com/google-deepmind/formal-papers/blob/73c/PaperLib/NumberTheory/SumTwoSquares/LandauSieve.lean",
            "lines": 1006, "doc": "# Landau Counting Bounds", "on_default_branch": False}])
        from aquifer_mcp.main import compact_source
        c = compact_source(r)
        self.assertEqual(c["statements"][0]["upstream_pr"], 1)
        self.assertEqual(c["prior_art"]["upstream_prs"], [9504])

    async def test_indexed_proof_size_and_tree(self):
        """2026-12-16-erdos89-grid.md Plan friction 1: whether to skip KSSS depended on how large
        plby's proof of the weaker `erdos_88` was and on which tools (`Esseen`, `Gaussian*`)."""
        runs = []

        async def run(args, timeout=20):
            runs.append(args[-1])
            blobs = [{"type": "blob", "path": "Esseen.lean", "size": 149758},
                     {"type": "blob", "path": "README.md", "size": 99999999}] + [
                {"type": "blob", "path": f"sub/Gaussian{i}.lean", "size": 1000 * i} for i in range(1, 4)] + [
                {"type": "blob", "path": f"AKS{x}.lean", "size": 10} for x in ("Graph", "Family", "Prescribed")]
            return json.dumps({"tree": blobs + [{"type": "tree", "path": "sub"}]})

        async def fetch(repo, path, ref=None):
            return "import Mathlib\nimport ErdosProblems.Erdos88.Esseen\ntheorem x : True := trivial\n"

        rows = [{"repo": "plby/lean-proofs",
                 "url": "https://github.com/plby/lean-proofs/blob/HEAD/src/latest/ErdosProblems/Erdos88.lean"}]
        with patch.object(self.p, "_run", run), patch.object(self.p, "_fetch", fetch):
            await self.p.local_imports(rows)
            await self.p.local_imports([dict(r) for r in rows])
        self.assertEqual(runs, ["repos/plby/lean-proofs/git/trees/HEAD:src/latest/ErdosProblems/Erdos88?recursive=1"])
        r = rows[0]
        self.assertEqual((r["lines"], r["bytes"]), (3, 79))
        t = r["tree"]
        self.assertEqual(t["dir"], "src/latest/ErdosProblems/Erdos88")
        self.assertEqual(t["lean_files"], 7)
        self.assertEqual(t["largest"][:2], ["Esseen 146k", "Gaussian3 3k"])
        self.assertEqual(t["name_groups"], {"Gaussian": 3, "AKS": 3})

    def test_papers_a_statement_cites(self):
        """The papers come from the docstring (arXiv number) and the file's references it names by
        tag or by first author (Erdős 89 `grid_upper_bound`: "Erdős and Moser")."""
        refs = pa.module_references(FILE_89)
        self.assertEqual([(r.get("tag"), r.get("author"), r.get("title")) for r in refs], [
            ("Er46", "Erdős", "On sets of distances of n points"),
            ("GuKa15", "Guth", "On the Erdős distinct distances problem in the plane"),
            ("Mo52", "Moser", "On the different distances determined by n points"),
            (None, "Sawin", "An explicit lower bound for the unit distance problem")])
        grid = pa.statement_papers("The square grid construction, going back to Erdős and Moser, …", refs)
        self.assertEqual([pa.paper_label(p) for p in grid], ["Erdős, On sets of distances of n points",
                                                             "Moser, On the different distances determined by n points"])
        self.assertEqual([pa.paper_label(p) for p in pa.statement_papers("Guth and Katz [GuKa15] proved", refs)],
                         ["Guth, On the Erdős distinct distances problem in the plane"])
        sawin = pa.statement_papers("**Sawin's Lemma 2** (Sawin, [arXiv:2605.20579](https://arxiv.org/abs/2605.20579)).", refs)
        self.assertEqual(sawin, [{"arxiv": "2605.20579", "title": "An explicit lower bound for the unit distance problem",
                                  "author": "Sawin"}])
        self.assertEqual(pa.paper_query(sawin[0]), '"2605.20579"')
        # the docstring before a multi-line attribute (Erdős 90 `polynomial_lower_bound`)
        d = pa.parse_decls('/-- cites [*Remarks on the disproof*](https://arxiv.org/abs/2605.20695) -/\n'
                           '@[category research solved, AMS 52,\n  formal_proof using lean4 at "u"]\n'
                           'theorem t : True := trivial\n')
        self.assertEqual(pa.statement_papers(d[0]["doc"], []), [{"arxiv": "2605.20695", "title": "Remarks on the disproof"}])
        self.assertEqual(pa.statement_terms("Erdos90.sawin_lattice_reduction", sawin),
                         ["sawin_lattice_reduction", "SawinLatticeReduction", "Sawin", "2605.20579"])

    async def test_paper_search_and_mentions_in_indexed_proofs(self):
        """2026-12-16-erdos89-grid.md P1 and 2026-12-16-erdos90-lattice.md P1: formal-papers was
        searched by the paper by hand, and whether plby's `Erdos90b` contained Sawin's Lemma 2 was
        settled by reading `GeometricCore`."""
        path = os.path.join(self.tmp.name, "89.lean")
        with open(path, "w") as f:
            f.write(FILE_89)
        self.p.module_file = lambda corpus, module: path if module == "FormalConjectures.ErdosProblems.«89»" else None
        ann = json.dumps({"subject": [{"role": "proves", "citation": {"title": "On Sets of Distances of $n$ Points"}}],
                          "object": [{"location": {"module": "PaperLib.Geometry.Grid", "declaration": f"grid_{i}"}}
                                     for i in range(7)]}) + "\n" + json.dumps(
            {"subject": [{"role": "states", "citation": {"title": "Another paper"}}],
             "object": [{"location": {"module": "PaperLib.Geometry.Grid", "declaration": "other"}}]})
        searched = []

        class Proc:
            returncode = 0

            def __init__(self, q):
                self.q = q

            async def communicate(self):
                hits = {'"On sets of distances of n points"': [
                    ("google-deepmind/formal-papers", "annotations/PaperLib/Geometry/Grid.jsonl"),
                    ("a/copy", "FormalConjectures/ErdosProblems/89.lean"),  # a copy of the statement
                    ("google-deepmind/formal-conjectures", "x.lean"),
                    ("b/notes", "notes.md"),
                    ("c/proofs", "Grid.lean")]}.get(self.q, [])
                return json.dumps([{"repository": {"nameWithOwner": r}, "path": p} for r, p in hits]).encode(), b""

        async def fake_exec(*args, **kw):
            if args[:3] == ("gh", "search", "code"):
                searched.append(args[3])
            return Proc(args[3])

        files = {"annotations/PaperLib/Geometry/Grid.jsonl": ann,
                 "src/ErdosProblems/Erdos89.lean": "import Mathlib\ntheorem erdos_89_grid : True := trivial\n",
                 "src/ErdosProblems/Erdos89/Core.lean": "/-- after Moser (1952) -/\ntheorem GridUpperBoundAux : True := trivial\n"}

        async def fetch(repo, p, ref=None):
            return files.get(p)

        async def run(args, timeout=20):
            return json.dumps({"tree": [{"type": "blob", "path": "Core.lean", "size": 10}]})

        async def no_search(names):
            return {}, [], None
        with open(self.p.index_path, "w") as f:
            f.write(json.dumps({"problem": "erdos:89", "repo": "plby/lean-proofs", "license": "none",
                                "url": "https://github.com/plby/lean-proofs/blob/HEAD/src/ErdosProblems/Erdos89.lean"}) + "\n")
        stmts = lambda: [{"name": "Erdos89.erdos_89.variants.grid_upper_bound", "corpus": "fc",  # noqa: E731
                          "module": "FormalConjectures.ErdosProblems.«89»"},
                         {"name": "Erdos90.sawin_lattice_reduction", "module": "FormalConjectures.ErdosProblems.«90»"}]
        async def no_upstream(modules):
            return {}, None, []

        async def no_prs(modules):
            return [], []
        with patch.object(pa, "prior_art", self.p), patch.object(self.p, "code_search", no_search), \
                patch.object(self.p, "upstream", no_upstream), patch.object(self.p, "upstream_prs", no_prs), \
                patch.object(self.p, "_fetch", fetch), patch.object(self.p, "_run", run), \
                patch("asyncio.create_subprocess_exec", fake_exec):
            short = await pa.attach({"ok": True, "statements": stmts()}, "erdos:89", False)
            r = await pa.attach({"ok": True, "statements": stmts()}, "erdos:89")
        # Erdős and Moser; only the own file's statements; cached for the second call
        self.assertEqual(searched, ['"On sets of distances of n points"', '"On the different distances determined by n points"'])
        s = r["statements"][0]
        self.assertEqual(s["public_proofs_by_paper"], {"Erdős, On sets of distances of n points": {
            "c/proofs": ["Grid.lean"], "google-deepmind/formal-papers": ["PaperLib/Geometry/Grid.lean"]}})
        self.assertNotIn("public_proofs_by_paper", r["statements"][1])
        found = {e["paper"]: e for e in r["prior_art"]["papers"]["found"]}
        fp = found["Erdős, On sets of distances of n points"]["formal_papers"][0]
        self.assertEqual(fp["module"], "PaperLib.Geometry.Grid")
        self.assertEqual(fp["proves"], {"count": 7, "last": ["grid_4", "grid_5", "grid_6"]})
        self.assertNotIn("states", fp)  # another paper's
        self.assertIn("none", found["Moser, On the different distances determined by n points"])
        self.assertEqual({e["paper"]: e["files"] for e in short["prior_art"]["papers"]["found"]},
                         {"Erdős, On sets of distances of n points": 2,
                          "Moser, On the different distances determined by n points": 0})
        from aquifer_mcp.main import compact_source
        c = compact_source(short)
        self.assertEqual(c["statements"][0]["public_proofs_by_paper"], 2)
        self.assertEqual(c["prior_art"]["papers"]["Moser, On the different distances determined by n points"], 0)
        # the indexed proof names the statement in CamelCase and its paper's author; `Erdős` is in its path
        m = r["prior_art"]["repos"][0]["mentions"]["grid_upper_bound"]
        self.assertEqual(m, {"GridUpperBound": ["Core.lean:2: theorem GridUpperBoundAux : True := trivial"],
                             "Moser": ["Core.lean:1: /-- after Moser (1952) -/"]})

    async def test_mentions_none(self):
        """Erdős 90: no file of plby's `Erdos90b` names Sawin's Lemma 2, Sawin or the arXiv number."""
        rows = [{"repo": "plby/lean-proofs",
                 "url": "https://github.com/plby/lean-proofs/blob/HEAD/src/ErdosProblems/Erdos90b.lean"}]

        async def fetch(repo, p, ref=None):
            return "import Mathlib\ntheorem geometric_core : True := trivial\n"

        async def run(args, timeout=20):
            return json.dumps({"tree": [{"type": "blob", "path": "GeometricCore.lean", "size": 28000}]})
        terms = {"sawin_lattice_reduction": ["sawin_lattice_reduction", "SawinLatticeReduction", "Sawin", "2605.20579"]}
        with patch.object(self.p, "_fetch", fetch), patch.object(self.p, "_run", run):
            await self.p.local_imports(rows, terms)
        self.assertEqual(rows[0]["mentions"], {"sawin_lattice_reduction":
                         "none of sawin_lattice_reduction, SawinLatticeReduction, Sawin, 2605.20579 in 2 .lean files"})

    def test_query_drops_the_namespace_only(self):
        self.assertEqual(pa.PriorArt.query_for("Erdos43.erdos_43.parts.ii"), "erdos_43.parts.ii")
        self.assertEqual(pa.PriorArt.query_for("erdos_43.parts.ii"), "erdos_43.parts.ii")

    def test_mark_work_on_any_result(self):
        with patch.object(pa, "prior_art", self.p):
            r = pa.mark_work({"result": {"name": "Erdos50.erdos_50_singular"}})
        self.assertEqual(r["result"]["work_proof"]["file"], "dogfood/Erdos50Singular.lean")


if __name__ == "__main__":
    unittest.main()
