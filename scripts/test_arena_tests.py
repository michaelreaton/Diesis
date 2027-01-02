"""Checks that a new, changed or missing Arena test and a wrong verdict are all reported."""

import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import tarfile
import tempfile
import unittest

tool = runpy.run_path(str(Path(__file__).with_name("arena-tests.py")))
RUNNER = 'read -r status _ < "$1"\nexit "$status"\n'  # a test file here holds the status to answer with


class ArenaTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)
        self.data, self.tree, self.fetched, self.later = self.work / "data", self.work / "tree", [], []
        (self.tree / "scripts").mkdir(parents=True)
        (self.tree / "scripts/arena-check.sh").write_text(RUNNER)
        sync = tool["sync"].__globals__
        saved = {name: sync[name] for name in ("fetch", "unpublished")}
        self.addCleanup(sync.update, saved)
        sync.update(fetch=self.fetch, unpublished=lambda data, revision: self.later)
        self.publish({"good/one": ("accept", 0), "bad/two": ("reject", 1), "library": ("either", 2)})

    def publish(self, tests, offered=None):
        self.tests, self.offered = tests, tests if offered is None else offered

    def fetch(self, name, to):
        self.fetched.append(name)
        if name == "results.json":
            rows = [dict(name=n, outcome=o, sha256=hashlib.sha256(f"{s} {n}\n".encode()).hexdigest()) for n, (o, s) in self.tests.items()]
            rows[0]["timeout"] = 70
            to.write_text(json.dumps(dict(meta=dict(git_revision="0" * 40, timestamp="now"), tests=rows)))
            return
        with tarfile.open(to, "w:gz") as archive:
            for test in self.offered:
                text = f"{self.tests[test][1]} {test}\n".encode()
                entry = tarfile.TarInfo(test + ".ndjson")
                entry.size = len(text)
                archive.addfile(entry, io.BytesIO(text))

    def call(self, *args):
        text = io.StringIO()
        with contextlib.redirect_stdout(text), contextlib.redirect_stderr(text):
            status = tool["main"]([str(self.data), *map(str, args)])
        return status, text.getvalue()

    def run_all(self, name):
        return self.call("run", self.tree, "managed", self.work / name)

    def test_everything_held_and_as_expected(self):
        status, text = self.run_all("out")
        self.assertEqual(status, 0, text)
        self.assertIn("3 of 3 as expected, 0 wrong, 0 not covered", text)

    def test_the_list_has_the_limit_of_each_test(self):
        self.call("sync")
        tests = json.loads((self.data / "current.json").read_text())["tests"]
        self.assertEqual({"good/one": 70, "bad/two": None, "library": None}, {t["name"]: t["timeout"] for t in tests})

    def test_a_wrong_verdict_fails(self):
        for outcome, answer in [("accept", 1), ("accept", 2), ("reject", 0), ("reject", 2), ("either", 3)]:
            with self.subTest(outcome=outcome, answer=answer):
                self.publish({"good/one": ("accept", 0), "bad/two": (outcome, answer)})
                status, text = self.run_all(f"out-{outcome}-{answer}")
                self.assertEqual(status, 1, text)
                self.assertIn("WRONG bad/two", text)

    def test_a_missing_test_fails_the_run_too(self):
        self.publish(self.tests, offered=["good/one", "bad/two"])
        for status, text in [self.call("sync"), self.run_all("out")]:
            self.assertEqual(status, 1, text)
            self.assertIn("MISSING library", text)

    def test_a_folder_of_built_files_supplies_what_the_archive_lacks(self):
        self.publish(self.tests, offered=["good/one", "bad/two"])
        (self.work / "built").mkdir()
        (self.work / "built/any-name.ndjson").write_text("2 library\n")
        self.data.mkdir()
        (self.data / "extra.txt").write_text(f"{self.work / 'built'}\n")
        self.assertEqual(self.call("sync")[0], 0)
        (self.work / "built/any-name.ndjson").write_text("2 library changed\n")
        self.assertEqual(self.call("sync")[0], 1)

    def test_a_folder_of_built_files_has_a_whole_path(self):
        """The program that gets the path runs in another folder, where the same name can be another file."""
        here = Path.cwd()
        self.addCleanup(os.chdir, here)
        self.publish(self.tests, offered=["good/one", "bad/two"])
        for folder, text in ((self.work, "2 library\n"), (self.tree, "0 another one\n")):
            (folder / "built").mkdir()
            (folder / "built/library.ndjson").write_text(text)
        self.data.mkdir()
        (self.data / "extra.txt").write_text("built\n")
        os.chdir(self.work)
        status, text = self.run_all("out")
        self.assertEqual(status, 0, text)
        self.assertIn("3 of 3 as expected", text)
        self.assertTrue(all(Path(test["path"]).is_absolute() for test in json.loads((self.data / "current.json").read_text())["tests"]))

    def test_a_file_put_in_the_place_of_another_is_read_again(self):
        # With the size and the time of the first one, as `cp -p` leaves it.
        self.call("sync")
        self.data.joinpath("extra.txt").write_text(f"{self.work / 'built'}\n")
        (self.work / "built").mkdir()
        file, other = self.work / "built/library.ndjson", self.work / "other"
        self.publish(self.tests | {"late": ("reject", 1)}, offered=["good/one"])
        file.write_text("1 late\n")
        self.call("sync")
        other.write_text("0 late\n")
        os.utime(other, ns=(file.stat().st_atime_ns, file.stat().st_mtime_ns))
        other.rename(file)
        status, text = self.call("sync")
        self.assertEqual(status, 1, text)
        self.assertIn("late", text)

    def test_new_and_changed_tests_are_named(self):
        self.call("sync")
        self.publish({"good/one": ("accept", 2), "bad/two": ("reject", 1), "bad/three": ("reject", 1)})
        status, text = self.call("sync")
        self.assertEqual(status, 0, text)
        self.assertIn("CHANGED good/one", text)
        self.assertIn("NEW bad/three", text)
        self.assertNotIn("bad/two", text)

    def test_a_test_no_run_has_used_yet_fails(self):
        self.later = ["A\ttests/four.yaml"]
        status, text = self.call("sync")
        self.assertEqual(status, 1, text)
        self.assertIn("tests/four.yaml", text)

    def test_the_archive_is_fetched_once_for_a_run(self):
        self.call("sync")
        self.call("sync")
        self.assertEqual(self.fetched, ["results.json", "lean-arena-tests.tar.gz", "results.json"])

    def test_each_mode_is_told_to_the_script(self):
        (self.tree / "scripts/arena-check.sh").write_text('env | grep "^DIESIS_" | grep -v "^DIESIS_ARENA_BIN=" || true\n' + RUNNER)
        for mode, expected in [("native", ""), ("managed", "DIESIS_ARENA_CPUINFO=/dev/null\n"), ("steps0", "DIESIS_FIRST_THREAD_STEPS=0\n")]:
            status, text = self.call("run", self.tree, mode, self.work / mode)
            self.assertEqual(status, 0, text)
            self.assertEqual((self.work / mode / "good_one.out").read_text(), expected)

    def test_bad_arguments_run_nothing(self):
        for args in [(), ("run",), ("run", self.tree, "fast", self.work / "out")]:
            self.assertEqual(self.call(*args)[0], 2)
        self.assertEqual(self.fetched, [])


if __name__ == "__main__":
    unittest.main()
