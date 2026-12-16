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

        async def local_imports(rows):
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
        self.assertEqual(len(fetched), 3)  # cached: a file at a commit does not change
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
            "lines": 1006, "doc": "# Landau Counting Bounds"}])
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

    def test_query_drops_the_namespace_only(self):
        self.assertEqual(pa.PriorArt.query_for("Erdos43.erdos_43.parts.ii"), "erdos_43.parts.ii")
        self.assertEqual(pa.PriorArt.query_for("erdos_43.parts.ii"), "erdos_43.parts.ii")

    def test_mark_work_on_any_result(self):
        with patch.object(pa, "prior_art", self.p):
            r = pa.mark_work({"result": {"name": "Erdos50.erdos_50_singular"}})
        self.assertEqual(r["result"]["work_proof"]["file"], "dogfood/Erdos50Singular.lean")


if __name__ == "__main__":
    unittest.main()
