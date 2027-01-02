"""Run with python3 -B scripts/test_update_reports.py."""

import copy
import json
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
update = runpy.run_path(str(Path(__file__).with_name("update-reports.py")))
COUNT = runpy.run_path(str(Path(__file__).with_name("check-reports.py")))["COUNT"]  # the pictures have numbers from there too
TAIL = "Checked   812,809   definitions\nAssumed         4   axioms\nFailed          0\nBudget          0   declined\n"
JOB = "https://github.com/leanprover/lean-kernel-arena/actions/runs/{}/job/2"


def results(**mathlib):
    """A small Arena: for each checker its instructions in billions and its seconds for Mathlib."""
    tests = [{"name": name, "outcome": outcome, "lean_version": "4.38.0-rc1"} for name, outcome in
             (("init-prelude", "accept"), ("init", "accept"), ("mathlib", "accept"), ("bad", "reject"), ("odd", "either"))]
    rows = [{"checker": checker, "test": test["name"], "status": "rejected" if test["outcome"] == "reject" else "accepted", "instructions": billions * 10**9, "wall_time": seconds, "cpu_time": seconds,
             "max_rss": 2**30, "checker_hash": checker, "checker_commit_date": "2026-12-31", "date": "2027-01-01 01:00:00 UTC", "github_job_url": JOB.format(1), "test_hash": "h", "stdout": TAIL} for checker, (billions, seconds) in mathlib.items() for test in tests]
    return {"meta": {"timestamp": "2027-01-01 01:00:11 UTC", "github_action_url": JOB.format(3)}, "tests": tests, "results": rows,
            "checkers": [{"name": checker, "version": "9.1.0", "threads": 8, "commit_date": "2026-12-31"} for checker in mathlib]}


def small():
    return results(quick=(50, 30.0), diesis=(80, 13.0), slow=(90, 5.0), official=(7000, 649.0))


class ArenaTests(unittest.TestCase):
    def test_the_place_is_that_of_the_leaderboard(self):
        new = update["keep"](small(), {})
        self.assertEqual((new["place"], new["checkers"], [row["name"] for row in new["table"]], new["faster count"], new["faster"][0]["name"]), (2, 4, ["quick", "diesis", "slow", "official"], 1, "slow"))
        self.assertIn("**Diesis 9.1.0 placed 2nd of 4** on 1 January 2027", update["in_readme"](new))
        self.assertIn("The table shows all checkers.", update["in_ranking"](new))
        self.assertIn("same type of machine:", update["in_readme"](new))

    def test_a_checker_with_a_wrong_verdict_stands_behind(self):
        arena = small()
        next(r for r in arena["results"] if r["checker"] == "quick" and r["test"] == "bad")["status"] = "accepted"
        new = update["keep"](arena, {})
        self.assertEqual((new["place"], [row["wrong"] for row in new["table"]]), (1, [0, 0, 0, 1]))
        self.assertIn("No checker stands before it", update["in_readme"](new))

    def test_nothing_is_written_when_diesis_is_wrong_or_silent(self):
        for test, status in (("bad", "accepted"), ("mathlib", "timeout"), ("init", "declined")):
            arena = small()
            next(r for r in arena["results"] if r["checker"] == "diesis" and r["test"] == test)["status"] = status
            with self.assertRaises(update["Unfit"], msg=test):
                update["keep"](arena, {})

    def newer(self, test="bad", lean="4.39.0-nightly-2026-12-20", status="declined", said="BadHeader at line 1: Expected Lean 4.38.0-rc1 (4b0b4e960f459d46bcc702df65fcda065cba602f) with lean4export 3.2.0."):
        arena = small()
        next(t for t in arena["tests"] if t["name"] == test)["lean_version"] = lean
        next(r for r in arena["results"] if r["checker"] == "diesis" and r["test"] == test).update(status=status, stdout=f"Reading /home/runner/{test}.ndjson ...\nDECLINED  the export is in a format this checker does not read: {said}\n")
        return arena

    def test_a_test_from_a_newer_lean_may_be_declined_and_the_pages_say_so(self):
        arena = self.newer()
        arena["tests"].append({"name": "bad2", "outcome": "reject", "lean_version": "4.38.0-rc1"})
        arena["results"] += [{**r, "test": "bad2", "status": "rejected"} for r in arena["results"] if r["test"] == "bad"]
        new = update["keep"](arena, {})
        self.assertEqual(new["declined"], {"accept": 0, "reject": 1, "either": 0})
        self.assertIn("gave the expected verdict on 4 of the 5 tests that have one. It declined one test from a version of Lean newer than 4.38.0-rc1.", update["in_readme"](new))
        ranking = update["in_ranking"](new)
        for words in ("on 4 of the 5 tests that have one: it accepted\nall 3 valid files and rejected 1 of the 2 invalid ones. It declined one test", "accepted all 3 valid inputs and rejected 1 of the 2 invalid\n", "There was one decline and no timeout."):
            self.assertIn(words, ranking)
        self.assertIn("It gave no wrong verdict. It declined one test from a version of Lean newer than 4.38.0-rc1.", update["in_package"](new))
        for page in (update["in_readme"](new), ranking, update["in_package"](new)):
            self.assertNotRegex(page, r"every (in)?valid|declined none|no declines")

    def test_only_the_reason_that_diesis_gave_excuses_a_declined_test(self):
        odd = self.newer(test="odd")
        self.assertEqual(update["keep"](odd, {})["declined"], {"accept": 0, "reject": 0, "either": 1})
        self.assertIn("it accepted none and rejected\nnone. There was one decline and no timeout.", update["in_ranking"](update["keep"](odd, {})))
        header = "BadHeader at line 1: Expected Lean 4.38.0-rc1 (4b0b4e960f459d46bcc702df65fcda065cba602f) with lean4export 3.2.0."
        for arena in (self.newer(test="odd", status="timeout"), self.newer(test="odd", status="error"), self.newer(test="odd", said="the budget ran out"), self.newer(test="odd", lean="4.38.0-rc1"), self.newer(test="odd", lean="4.37.1"),
                      self.newer(test="odd", said="BadHeader at line 1: Expected Lean 4.37.1 (4b0b4e960f459d46bcc702df65fcda065cba602f) with lean4export 3.2.0."), self.newer(test="odd", lean="[4.39.0](https://example.org)"), self.newer(status="accepted"),
                      self.newer(test="odd", said=f"the budget ran out, and not {header}"), self.newer(test="odd", said=header[:45]), self.newer(test="odd", said=header.replace("rc1", "rc2")), self.newer(test="odd", said=header + "\nDECLINED  the budget ran out"),
                      # What stands in the table of times has to be a whole check.
                      self.newer(test="mathlib"), self.newer(test="init"), self.newer(test="init-prelude")):
            with self.assertRaises(update["Unfit"]):
                update["keep"](arena, {})

    def test_an_outcome_that_nobody_knows_stops_it_also_for_a_declined_test(self):
        for outcome in ("unknown", None):
            arena = self.newer()
            next(t for t in arena["tests"] if t["name"] == "bad")["outcome"] = outcome
            with self.assertRaises(update["Unfit"]):
                update["keep"](arena, {})

    def test_two_answers_to_one_test_are_no_answer(self):
        arena = small()
        arena["results"].insert(0, {**next(r for r in arena["results"] if r["checker"] == "diesis" and r["test"] == "bad"), "status": "accepted"})
        with self.assertRaises(update["Unfit"]):
            update["keep"](arena, {})

    def test_nothing_is_written_from_results_that_are_not_whole(self):
        def less(arena):
            arena["results"].pop()

        def old(arena):
            next(c for c in arena["checkers"] if c["name"] == "diesis")["commit_date"] = None

        def negative(arena):
            next(r for r in arena["results"] if r["checker"] == "diesis" and r["test"] == "init")["wall_time"] = -3.5

        def tiny(arena):
            next(r for r in arena["results"] if r["checker"] == "quick" and r["test"] == "mathlib")["instructions"] = 0.5

        def huge(arena):
            next(r for r in arena["results"] if r["checker"] == "slow" and r["test"] == "mathlib")["max_rss"] = 1e300

        def alone(arena):
            next(c for c in arena["checkers"] if c["name"] == "diesis")["threads"] = 1

        for change in (less, old, negative, tiny, huge, alone):
            arena = small()
            change(arena)
            with self.assertRaises(update["Unfit"], msg=change.__name__):
                update["keep"](arena, {})

    def test_a_checker_without_a_count_can_be_faster_and_a_timeout_ends_a_tie(self):
        arena = results(aaa=(80, 10.0), diesis=(80, 13.0), official=(90, 30.0), b=(91, 40.0), c=(92, 40.0), d=(93, 40.0), e=(94, 40.0))
        with self.assertRaises(update["Unfit"]):
            update["keep"](arena, {})
        next(r for r in arena["results"] if r["checker"] == "aaa" and r["test"] == "init-prelude")["status"] = "timeout"
        self.assertEqual(update["keep"](arena, {})["place"], 1)
        next(r for r in arena["results"] if r["checker"] == "aaa" and r["test"] == "mathlib")["instructions"] = 0
        new = update["keep"](arena, {})
        self.assertEqual((new["place"], new["faster count"]), (1, 1))

    def test_what_comes_from_elsewhere_has_to_have_the_form_that_we_expect(self):
        for name, job in (("quick](https://example.org)", JOB.format(1)), ("<b>quick</b>", JOB.format(1)), ("quick __look here__", JOB.format(1)), ("quick", "https://example.org/job/2"), ("quick", JOB.format(1) + "?a")):
            arena = small()
            for row in arena["results"]:
                if row["checker"] == "quick":
                    row["checker"], row["github_job_url"] = name, job
            arena["checkers"][0]["name"] = name
            with self.assertRaises(update["Unfit"], msg=name + job):
                update["keep"](arena, {})

    def test_a_fault_leaves_everything_as_it_was(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name in ("README.md", "docs/arena.md", "docs/nuget.md", update["DRAW"], update["ARENA"], COUNT, "scripts/update-reports.py"):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(ROOT / name, root / name)
            (root / "docs/nuget.md").write_text("no place for it", encoding="utf-8")
            (root / "new.json").write_text(json.dumps(small()), encoding="utf-8")
            before = {path: path.read_bytes() for path in root.rglob("*") if path.is_file()}
            run = subprocess.run([sys.executable, "-B", str(root / "scripts/update-reports.py"), "--results", str(root / "new.json")], capture_output=True, text=True)
            self.assertEqual(run.returncode, 1)
            self.assertIn("Unfit", run.stderr)
            self.assertEqual({path: path.read_bytes() for path in root.rglob("*") if path.is_file()}, before)

    def test_the_figures_of_the_version_before_are_kept(self):
        before = update["keep"](small(), {})
        arena = small()
        arena["checkers"][1]["version"] = "9.2.0"
        new = update["keep"](arena, before)
        self.assertEqual((new["before"]["version"], new["before"]["instructions"]), ("9.1.0", 80 * 10**9))
        self.assertEqual(update["keep"](arena, new)["before"], new["before"])

    def test_every_page_is_written_from_the_figures(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name in ("README.md", "docs/arena.md", "docs/nuget.md", update["DRAW"], update["ARENA"], COUNT):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(ROOT / name, root / name)
            figures = json.loads((root / update["ARENA"]).read_text(encoding="utf-8"))
            self.assertEqual([name for name, text in update["arena_pages"](root, figures) if text != (root / name).read_text(encoding="utf-8")], [])
            other = copy.deepcopy(figures)
            other["workloads"]["Mathlib"]["wall"], other["place"] = 7.0, 3
            (root / update["ARENA"]).write_text(json.dumps(other), encoding="utf-8")
            pages = dict(update["arena_pages"](root, other))
            self.assertIn("checks all of Mathlib in 7 seconds", pages["README.md"])
            self.assertIn("and 7 on the clock.", pages["README.md"])
            for page in pages.values():
                self.assertIn("placed 3rd of", page)
            (root / "README.md").write_text("no place for it", encoding="utf-8")
            with self.assertRaises(update["Unfit"]):
                list(update["arena_pages"](root, figures))


if __name__ == "__main__":
    unittest.main()
