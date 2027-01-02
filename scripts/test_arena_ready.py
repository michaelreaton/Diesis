"""Checks that nothing goes to the Arena unless everything was checked for that very commit, with one and the same build."""

import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import types
import unittest
import unittest.mock

ROOT = Path(__file__).resolve().parent.parent
tool = runpy.run_path(str(Path(__file__).with_name("arena-ready.py")))
run_of = tool["Run"]

ENTRY = """description: |
  The checker reads a file. It was tried on @large-tests@ wrong exports
  in a file with @large-terms@ terms.

  The [notes](https://github.com/example/checker/blob/@REV@/notes.md) say more.
language: csharp
version: "@VERSION@"
rev: "@REV@"
build: |
  mkdir -p arena-bin .dotnet
  cp checker.sh arena-bin/checker
  cp dotnet.sh .dotnet/dotnet
  chmod +x .dotnet/dotnet
  ln -s ../.dotnet arena-bin/runtime
run: |
  env | grep '^DIESIS_' && exit 70
  exec bash arena-bin/checker "$IN"
"""
EVIDENCE = """# Evidence

## diesis

| The entry says | Behind it |
|---|---|
| The checker reads a file. | [`read -r`](../checker.sh) |
| It was tried on @large-tests@ wrong exports in a file with @large-terms@ terms. | Measured by step `large` |
| The [notes](https://github.com/example/checker/blob/@REV@/notes.md) say more. | [Notes](../notes.md#what-it-does) |
"""
# A test file holds the status to answer with.
CHECKER = 'read -r status _ < "$1"\nexit "$status"\n'
# Stands for .NET, and so for the program that puts files into large ones: it writes the report that this would give, or another one that a test asks for.
DOTNET = """#!/usr/bin/env python3
import hashlib, json, os, pathlib, sys
words, work, top = sys.argv[1:], pathlib.Path(os.environ["DOTNET_CLI_HOME"]).parent, pathlib.Path("@TOP@")
option = lambda name: pathlib.Path(words[words.index(name) + 1])
if words[0] == "build":
    sys.exit()
with (top / "asked.txt").open("a") as file:
    file.write(("copies" if "--copies" in words else option("--large").stem) + " ")
if "--copies" in words:
    option("--to").write_bytes(b"large " + option("--of").read_bytes())
    sys.exit()
exit, host = 0, option("--large")
said = dict(LargeSha256=hashlib.sha256(host.read_bytes()).hexdigest(), HostTerms=1200000, Tests=[dict(Name=t["name"], Sha256=t["sha256"], WhyNot=None, Rows=[
    dict(Place=place, What=what, At=at, Exit=answer) for at, place in enumerate(("beginning", "middle", "end")) for what, answer in (("wrong", 1), ("right", 0))])
    for t in json.loads(pathlib.Path(words[-1]).read_text())["tests"]])
rows = said["Tests"][0]["Rows"]
if (top / "fault.py").exists():
    exec((top / "fault.py").read_text())
with option("--report").open("x") as file:
    file.write(json.dumps(said))
sys.exit(exit)
"""
TESTS = {"good/one": ("accept", 0), "bad/two": ("reject", 1), "init-prelude": ("accept", 0), "odd/three": ("either", 2)}


class Ready(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.top = Path(folder.name)
        self.repo, self.data, self.work = self.top / "repo", self.top / "data", self.top / "work"
        for name, text in {"arena/diesis.yaml": ENTRY, "arena/evidence.md": EVIDENCE, "arena/declined.json": '{"diesis": []}', "checker.sh": CHECKER, "dotnet.sh": DOTNET.replace("@TOP@", folder.name),
                           "notes.md": "# Notes\n\n## What it does\n", ".gitignore": "arena-bin\n.dotnet\n", "scripts/arena-ready.py": (ROOT / "scripts/arena-ready.py").read_text(),
                           "src/Diesis.Cli/Diesis.Cli.csproj": "<Project><PropertyGroup><Version>9.8.7</Version></PropertyGroup></Project>"}.items():
            self.write(name, text)
        self.write("scripts/arena-tests.py", 'import json\nSTATUSES = {"accept": (0,), "reject": (1,), "either": (0, 1, 2)}\n'
                   'def sync(data):\n    return json.loads((data / "current.json").read_text())\n')
        subprocess.run(["git", "init", "-q", "-b", "main"], cwd=self.repo, check=True)
        self.commit()
        self.publish(TESTS)
        # How many of the wrong ones go in, and where, is the same for the two entries of a test.
        self.instead(LARGE={"diesis": ((50, 1, 1 << 20),)})

    def instead(self, **names):
        """Puts something else into the script until the test ends."""
        changed = unittest.mock.patch.dict(run_of.step.__globals__, names)
        changed.start()
        self.addCleanup(changed.stop)

    def write(self, name, text):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def commit(self):
        subprocess.run(["git", "add", "-A"], cwd=self.repo, check=True)
        subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.com", "commit", "-q", "-m", "a"], cwd=self.repo, check=True)

    def publish(self, tests, missing=(), revision="0" * 40):
        self.data.mkdir(exist_ok=True)
        rows = []
        for name, (outcome, status) in tests.items():
            path = self.data / (name.replace("/", "-") + ".ndjson")
            path.write_text(f"{status} {name}\n")
            rows.append(dict(name=name, outcome=outcome, path=str(path), sha256=hashlib.sha256(path.read_bytes()).hexdigest(), **({} if name == "init-prelude" else {"timeout": 60})))
        (self.data / "current.json").write_text(json.dumps(dict(revision=revision, tests=rows, missing=list(missing))))

    def call(self, *args):
        text = io.StringIO()
        with contextlib.redirect_stdout(text), contextlib.redirect_stderr(text):
            status = tool["main"](list(map(str, args)))
        return status, text.getvalue()

    def run_entry(self, *more, commit="HEAD", work=None):
        """Every call has a new folder, as it has to."""
        self.calls = getattr(self, "calls", 0) + 1
        self.work = work or self.top / f"work{self.calls}"
        return self.call("run", "diesis", commit, "--data", self.data, "--work", self.work, "--source", self.repo, *more)

    def has_no_entry(self):
        return not (self.work / "diesis.yaml").exists() and not (self.work / "diesis.md").exists()

    def fault(self, text=""):
        """What the program for the large files does before it writes its report."""
        (self.top / "fault.py").write_text(text)

    def head(self):
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.repo, text=True).strip()

    def test_the_proof_is_read_again_by_checkers_that_say_what_they_read(self):
        proofs, bin = self.work / "proof/Proofs", self.top / "bin"
        proofs.mkdir(parents=True)
        bin.mkdir()
        (proofs / "Stored.olean").write_text("compiled")
        names = " ".join(tool["THEOREMS"])
        export = '{"meta":{}}\n{"in":1,"str":{"pre":0,"str":"{\\"thm\\":"}}\n{"axiom":{}}\n{"thm":{}}\n'
        programs = {"elan": f"echo {bin}/lean", "lean": "", "lake": 'shift; exec "$@"', "leanexport": f"printf %s '{export}'", "con-leche": "echo 'con-leche: accepted 2 declarations (--verified)'",
                    "nanoda_bin": f"echo {names}; echo Checked 3 declarations with no errors"}
        for name, text in programs.items():
            (bin / name).write_text(f"#!/bin/sh\n{text}\n")
            (bin / name).chmod(0o755)
        fast = self.top / "fast"
        fast.write_text("echo '  2 declarations, 9 terms, 1 names'\n")
        entry = object.__new__(run_of)
        entry.work, entry.log, entry.proved = self.work, self.top, tool["contents"](proofs)
        entry.diesis = lambda: types.SimpleNamespace(tree=self.repo, fields=dict(run=f"exec sh {fast}"), same=lambda: None)

        def second():
            with unittest.mock.patch.dict(os.environ, PATH=f"{bin}:{os.environ['PATH']}"), contextlib.redirect_stdout(io.StringIO()):
                return run_of.second(entry)

        found = second()
        self.assertEqual((["Diesis", "con-leche", "nanoda"], 2), (list(found["checkers"]), found["declarations"]))
        for file, text, why in ((fast, "exit 1\n", "Diesis did not accept"), (bin / "con-leche", "#!/bin/sh\nexit 2\n", "con-leche did not accept"),
                                (bin / "nanoda_bin", "#!/bin/sh\necho Checked 3 declarations with no errors\n", "does not have Allegro"),
                                # These accept, and have read something else, or do not say what.
                                (fast, "echo '  1 declarations, 9 terms'\n", "'Diesis'. read another number"), (fast, "echo accepted\n", "'Diesis'. read another number"),
                                (bin / "con-leche", "#!/bin/sh\necho 'con-leche: accepted 3 declarations (--verified)'\n", "'con-leche'. read another number"),
                                (bin / "nanoda_bin", f"#!/bin/sh\necho {names}; echo Checked 1 declarations with no errors\n", "'nanoda'. read another number"),
                                (bin / "leanexport", "#!/bin/sh\necho '{}'\n", "has 0 declarations"),
                                (fast, f"echo '  2 declarations, 9 terms'; echo >> '{self.work}/stored.ndjson'\n", "was changed while they ran"),
                                (fast, f"echo '  2 declarations, 9 terms'; echo >> '{bin}/con-leche'\n", "was changed while they ran"),
                                (proofs / "Stored.olean", "compiled from something else", "is not what the step proof left")):
            right = {path: path.read_text() for path in (file, bin / "con-leche")}
            file.write_text(text)
            with self.subTest(why), self.assertRaisesRegex(tool["Failed"], why):
                second()
            for path, before in right.items():
                path.write_text(before)

    def test_the_proof_is_read_again_by_the_entry_diesis_of_this_commit(self):
        entry = object.__new__(run_of)
        entry.work, entry.log, entry.commit, entry.options = self.top / "largo", self.top, self.head(), types.SimpleNamespace(source=self.repo)
        entry.work.mkdir()
        self.write("checker.sh", "exit 0\n")
        self.commit()
        found = entry.diesis()
        self.assertEqual((found.tree / "arena-bin/checker").read_text(), CHECKER)
        self.assertIn("arena-bin/checker", found.fields["run"])
        found.same()
        (found.tree / "arena-bin/checker").write_text("exit 0\n")
        with self.assertRaisesRegex(tool["Failed"], "not without changes"):
            found.same()

    def test_a_changed_sentence_is_taken_over_and_every_other_row_stays(self):
        other = "## diesis-largo\n\n| The entry says | Behind it |\n|---|---|\n| The checker reads a file. | [`read -r`](../checker.sh) |\n\nThe end.\n"
        self.write("arena/evidence.md", EVIDENCE + "\n" + other)
        self.write("arena/diesis.yaml", ENTRY.replace("reads a file", "reads one file"))
        wrong = tool["check_texts"](self.repo, ["diesis"], True)
        self.assertEqual(wrong, ["arena/evidence.md, diesis: nothing is behind 'The checker reads one file.'"])
        changed = EVIDENCE.replace("| The checker reads a file. | [`read -r`](../checker.sh) |", "| The checker reads one file. |  |")
        self.assertEqual((self.repo / "arena/evidence.md").read_text(), changed + "\n" + other)

    def test_all_steps_make_the_entry_with_the_numbers_of_this_run(self):
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        entry = (self.work / "diesis.yaml").read_text()
        self.assertNotRegex(entry, "@[A-Za-z-]+@")
        self.assertIn("It was tried on 1 wrong exports\n  in a file with 1.2 million terms.", entry)
        self.assertIn(f'rev: "{self.head()}"', entry)
        self.assertIn(f"/blob/{self.head()}/notes.md", entry)
        self.assertIn('version: "9.8.7"', entry)
        numbers = (self.work / "diesis.md").read_text()
        self.assertIn("4 tests of the Arena", numbers)
        self.assertIn("| init-prelude |", numbers)

    def test_some_steps_make_no_entry(self):
        # Also not if they are all there are.
        for steps, passed in (("tests,build", 2), ("texts,build,tests,large", 4)):
            status, text = self.run_entry("--steps", steps)
            self.assertEqual((status, text.count("passed"), self.has_no_entry()), (1, passed, True), text)
            self.assertIn("this writes no entry", text)
        status, text = self.run_entry("--steps", "tests")
        self.assertIn("this needs the step build", text)

    def test_a_folder_that_is_there_is_refused_and_left_as_it_is(self):
        """Nothing of an earlier call can be taken for a result of this one, and nothing of anybody is deleted."""
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        before = tool["marks"](self.work)
        status, text = self.run_entry(work=self.work)
        self.assertEqual(status, 1, text)
        self.assertIn("is there already", text)
        self.assertEqual(before, tool["marks"](self.work))
        empty = self.top / "empty"
        empty.mkdir()
        self.assertIn("is there already", self.run_entry(work=empty)[1])

    def test_what_is_not_committed_is_not_looked_at(self):
        self.write("checker.sh", "exit 0\n")
        self.assertEqual(self.run_entry()[0], 0)
        self.assertEqual((self.work / "src/checker.sh").read_text(), CHECKER)

    def test_a_clone_that_is_changed_after_the_build_gives_no_entry(self):
        changes = {
            "the program": "checker.write_text('exit 0')",
            # The same size and the same times.
            "the program, with its times": "old = checker.stat(); checker.write_text(checker.read_text().replace('status', 'sTatus')); os.utime(checker, ns=(old.st_atime_ns, old.st_mtime_ns))",
            # Another one in its place for a while, and then the first one again, as it was.
            "the program, and back": "moved = top / 'moved'; checker.rename(moved); checker.write_text('exit 0'); checker.unlink(); moved.rename(checker)",
            "who may run it": "checker.chmod(0o700)",
            "a link in its place": "moved = top / 'moved2'; checker.rename(moved); checker.symlink_to(moved)",
            "where a link leads": "runtime = tree / 'arena-bin/runtime'; runtime.unlink(); runtime.symlink_to(top)",
            ".NET": "(tree / '.dotnet/dotnet').write_text('exit 0')",
            "one more library": "(tree / 'arena-bin/more.dll').write_text('')",
            "the script of the entry": "(tree / 'checker.sh').write_text('exit 0')",
            "the version": "(tree / 'src/Diesis.Cli/Diesis.Cli.csproj').write_text('<Project><PropertyGroup><Version>9.9.9</Version></PropertyGroup></Project>')"}
        for name, change in changes.items():
            with self.subTest(name):
                self.fault(f"tree = work / 'src'; checker = tree / 'arena-bin/checker'; {change}")
                status, text = self.run_entry()
                self.assertEqual(status, 1, text)
                self.assertIn("large: FAILED", text)
                self.assertIn("not without changes", text)
                self.assertTrue(self.has_no_entry())

    def test_what_looks_the_same_is_read_again_at_the_end(self):
        """A clock that is set back, or a program that writes past the file system, could hide a change from a look at the files."""
        self.instead(marks=lambda folder: [])
        self.fault("checker = work / 'src/arena-bin/checker'; checker.write_text(checker.read_text().replace('status', 'sTatus'))")
        status, text = self.run_entry()
        self.assertEqual((status, self.has_no_entry()), (1, True), text)
        self.assertIn("though it looks the same", text)

    def test_paths_begin_where_the_command_was_given(self):
        # The programs that get them run in other folders.
        here = Path.cwd()
        self.addCleanup(os.chdir, here)
        os.chdir(self.top)
        Path("library.ndjson").write_text("large, too")
        status, text = self.call("run", "diesis", "HEAD", "--data", "data", "--work", "here", "--source", "repo", "--largest", "library.ndjson")
        self.assertEqual(status, 0, text)
        self.assertTrue((self.top / "here/diesis.yaml").exists())
        self.assertIn("inside of `library`", (self.top / "here/diesis.md").read_text())

    def test_what_is_in_a_folder_says_all_of_it(self):
        folder = self.top / "folder"
        folder.mkdir()
        for name in "ab":
            (folder / name).write_text("one")
        (folder / "link").symlink_to("a")
        said = [tool["contents"](folder)]
        for change in (lambda: ((folder / "link").unlink(), (folder / "link").symlink_to("b")), lambda: (folder / "a").write_text("two"), lambda: (folder / "a").chmod(0o700),
                       lambda: (folder / "a").rename(folder / "c"), lambda: (folder / "empty").mkdir()):
            change()
            said.append(tool["contents"](folder))
        self.assertEqual(len(set(said)), len(said), said)

    def test_a_build_that_changes_the_commit_gives_no_entry(self):
        # What is built then is not what the entry names.
        self.write("arena/diesis.yaml", ENTRY.replace("mkdir -p", "echo '# more' >> checker.sh; mkdir -p"))
        self.commit()
        status, text = self.run_entry()
        self.assertEqual((status, self.has_no_entry()), (1, True), text)
        self.assertRegex(text, r"build: FAILED: .* without changes: M checker\.sh")

    def test_a_build_that_failed_is_not_finished_by_hand(self):
        self.write("arena/diesis.yaml", ENTRY.replace("chmod +x .dotnet/dotnet", "chmod +x .dotnet/dotnet; exit 3"))
        self.commit()
        self.assertIn("build: FAILED", self.run_entry()[1])
        before = self.work
        self.assertIn("is there already", self.run_entry(work=before)[1])

    def test_the_checker_and_the_tests_stay_the_same_while_they_run(self):
        # The last one puts a copy with the same size and time there, and then the first one again.
        for name, more in [("itself", "echo >> \"$0\"\n"), ("the test", "echo >> \"$1\"\n"), ("one more file", "touch arena-bin/more\n"),
                           ("itself for a while", "cp -p \"$0\" first; cp -p \"$0\" other; mv other \"$0\"; mv first \"$0\"\n"), ("the test for a while", "cp -p \"$1\" \"$1.first\"; mv \"$1.first\" \"$1\"\n")]:
            with self.subTest(name):
                self.write("checker.sh", more + CHECKER)
                self.commit()
                self.publish(TESTS)
                status, text = self.run_entry("--side-by-side", "1")
                self.assertEqual((status, self.has_no_entry()), (1, True), text)
                self.assertIn("tests: FAILED", text)
                self.assertRegex(text, "was changed while the checker read it" if "test" in name else "not without changes")
                self.assertFalse((self.work / "tests.json").exists())

    def test_an_entry_is_checked_by_the_script_of_its_own_commit(self):
        self.write("scripts/arena-ready.py", "# another one\n")
        self.commit()
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("checked by the script of its own commit", text)

    def test_the_build_gets_nothing_of_ours(self):
        # The build takes every variable for a property of its projects, and reads files in the folders above.
        self.write("arena/diesis.yaml", ENTRY.replace("mkdir -p", "env > ../env.txt; mkdir -p"))
        self.commit()
        with unittest.mock.patch.dict(os.environ, LeanVersion="4.37.0", DIESIS_X="1", DOTNET_TieredPGO="0", MSBUILDX="1", CORECLR_X="1", GIT_DIR=str(self.top)):
            status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        found = {line.split("=")[0] for line in (self.work / "env.txt").read_text().splitlines()}
        self.assertEqual(found - set(tool["KEPT"]) - {"PWD", "SHLVL", "_", "OLDPWD"}, set())

    def test_no_settings_lie_above_a_clone(self):
        # Something writes them right beside the clone: while it is built, or later, before our own programs are.
        settings = "echo -p:LeanVersion=4.37.0 > ../Directory.Build.rsp"
        for step, name, text in (("build", "arena/diesis.yaml", ENTRY.replace("mkdir -p", f"{settings}; mkdir -p")), ("large", "checker.sh", f"{settings}\n{CHECKER}")):
            self.write("arena/diesis.yaml", ENTRY)
            self.write(name, text)
            self.commit()
            status, text = self.run_entry()
            self.assertEqual((status, self.has_no_entry()), (1, True), text)
            self.assertIn(f"{step}: FAILED: the build would read Directory.Build.rsp in {self.work}", text)
            self.assertFalse((self.work / "tools").exists())
        (self.top / "Directory.Build.rsp").write_text("-p:LeanVersion=4.37.0")
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn(f"the build would read Directory.Build.rsp in {self.top}", text)
        self.assertFalse(self.work.exists())

    def test_the_arena_has_the_same_tests_at_the_end(self):
        def later(tests, **more):
            """Publishes this while the last step runs."""
            before = (self.data / "current.json").read_text()
            self.publish(tests, **more)
            now = (self.data / "current.json").read_text()
            self.publish(TESTS)
            (self.data / "current.json").write_text(before)
            self.fault(f"pathlib.Path({str(self.data / 'current.json')!r}).write_text({now!r})")

        later(TESTS, revision="1" * 40)  # a later run of the Arena with the same tests
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        self.assertIn("revision 00000000", (self.work / "diesis.md").read_text())
        for name, tests in [("bad/four", TESTS | {"bad/four": ("reject", 0)}), ("good/one", TESTS | {"good/one": ("either", 0)}), ("bad/two", TESTS | {"bad/two": ("reject", 7)}),
                            ("odd/three", {k: v for k, v in TESTS.items() if k != "odd/three"})]:
            with self.subTest(name):
                self.publish(TESTS)
                later(tests)
                status, text = self.run_entry()
                self.assertEqual((status, self.has_no_entry()), (1, True), text)
                self.assertIn("large: passed", text)
                self.assertIn(f"the Arena has other tests than at the beginning: {name}\n", text)
        self.publish(TESTS)
        later(TESTS, missing=["bad/four"])
        status, text = self.run_entry()
        self.assertEqual((status, self.has_no_entry()), (1, True), text)
        self.assertIn("tests that are not here: bad/four", text)

    def test_a_test_whose_file_is_another_one_is_not_run(self):
        self.write("checker.sh", 'printf x >> "$1.ran"\n' + CHECKER)
        self.commit()
        (self.data / "bad-two.ndjson").write_text("1 something else\n")
        status, text = self.run_entry()
        self.assertEqual((status, self.has_no_entry()), (1, True), text)
        self.assertIn("is not the test bad/two of the Arena", text)
        self.assertFalse((self.data / "bad-two.ndjson.ran").exists())

    def test_more_large_files_can_be_named(self):
        host, other = self.top / "library.ndjson", self.top / "other/library.ndjson"
        self.assertIn("library.ndjson is not there", self.run_entry("--largest", host)[1])
        host.write_text("large, too")
        other.parent.mkdir()
        other.write_text("")
        self.assertIn("the same name", self.run_entry("--largest", host, "--largest", other)[1])
        self.publish(TESTS | {"bad/four": ("reject", 1), "bad/five": ("reject", 1)})
        for every, tests in ((1, 3), (2, 2), (3, 1)):
            status, text = self.run_entry("--largest", host, "--largest-every", every)
            self.assertEqual(status, 0, text)
            self.assertIn(f"- {tests} wrong tests inside of `library`", (self.work / "diesis.md").read_text())
            self.assertIn("- 3 wrong tests inside of `copies50`", (self.work / "diesis.md").read_text())
        self.assertEqual((self.top / "asked.txt").read_text(), "copies copies50 library " * 3)
        for none in ("0", "-1", "all"):
            with self.assertRaises(SystemExit):
                self.run_entry("--largest", host, "--largest-every", none)

    def test_all_large_copies_are_made_from_the_test_that_was_checked(self):
        """Somebody fetches the tests again while this runs, and the file gets its name from another one."""
        small = self.data / "init-prelude.ndjson"
        counted = tool["lines_of"]

        def changed(test):
            small.write_text("0 another prelude\n")
            return counted(test)

        self.instead(lines_of=changed)
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        self.assertEqual((self.work / "large/copies50.ndjson").read_text(), "large 0 init-prelude\n")
        # And if it was another one before.
        status, text = self.run_entry("--steps", "build,large")
        self.assertIn("large: FAILED", text)
        self.assertIn("is not the test init-prelude of the Arena", text)
        self.assertEqual((self.top / "asked.txt").read_text(), "copies copies50 ")

    def test_the_lines_are_counted_in_what_has_the_checksum(self):
        """A file with other contents lies there while the lines are counted, and is gone again afterwards."""
        wrong, copyfile = self.data / "bad-two.ndjson", shutil.copyfile
        text = wrong.read_text()

        def changed(path, to):
            wrong.write_text("a short one\n")
            return copyfile(path, to)

        self.fault(f"pathlib.Path({str(wrong)!r}).write_text({text!r})")
        with unittest.mock.patch("shutil.copyfile", changed):
            status, said = self.run_entry()
        self.assertEqual((status, self.has_no_entry()), (1, True), said)
        self.assertIn(f"large: FAILED: {wrong} is not the test bad/two of the Arena", said)

    def test_the_answers_about_one_large_file_are_not_written_over_those_about_another(self):
        hosts = [self.top / f"{name}.ndjson" for name in ("library-tests", "library")]
        for host in hosts:
            host.write_text(host.stem)
        status, text = self.run_entry(*(word for host in hosts for word in ("--largest", host)))
        self.assertEqual(status, 0, text)
        for host in hosts:
            found = json.loads((self.work / f"large-answers/{host.stem}.json").read_text())
            self.assertEqual(found["LargeSha256"], hashlib.sha256(host.read_bytes()).hexdigest())

    def test_a_large_file_stays_the_one_that_was_there_at_the_beginning(self):
        host = self.top / "library.ndjson"
        self.write("arena/diesis.yaml", ENTRY.replace("mkdir -p", f"if test -e {self.top}/change; then echo other > {host}; fi; mkdir -p"))
        self.commit()
        for name, change, fault in (("while it is asked about", False, "host.write_text('other')"), ("and is back at the end", False, "said['LargeSha256'] = 'of another one'"), ("while it is built", True, "")):
            with self.subTest(name):
                host.write_text("large, too")
                if change:
                    (self.top / "change").touch()
                self.fault(f"if host.stem == 'library': {fault or 'pass'}")
                status, text = self.run_entry("--largest", host)
                self.assertEqual((status, self.has_no_entry()), (1, True), text)
                self.assertIn(f"large: FAILED: {host} is another file than before", text)

    def test_an_entry_has_its_name_only_when_all_of_it_is_written(self):
        write = Path.write_text
        for name in ("diesis.md", "diesis.yaml"):
            def half(path, text, *args, **more):
                if not path.name.startswith(name):
                    return write(path, text, *args, **more)
                write(path, text[:len(text) // 2], *args, **more)
                raise OSError("no space")

            with self.subTest(name), unittest.mock.patch.object(Path, "write_text", half):
                self.assertRaisesRegex(OSError, "no space", self.run_entry)
                self.assertFalse((self.work / name).exists())
                # It is the last one.
                self.assertFalse((self.work / "diesis.yaml").exists())

    def test_a_wrong_answer_a_missing_test_and_an_unexpected_decline_fail(self):
        for name, tests, missing, said in [
                ("accepts", TESTS | {"bad/two": ("reject", 0)}, (), "bad/two (exit 0)"), ("rejects", TESTS | {"good/one": ("accept", 1)}, (), "good/one (exit 1)"),
                ("declines", TESTS | {"good/one": ("accept", 2)}, (), "good/one (exit 2)"), ("breaks", TESTS | {"odd/three": ("either", 70)}, (), "odd/three (exit 70)"),
                ("lacks", TESTS, ["bad/four"], "bad/four")]:
            with self.subTest(name):
                self.publish(tests, missing)
                status, text = self.run_entry()
                self.assertEqual((status, self.has_no_entry()), (1, True), text)
                self.assertIn("tests: FAILED", text)
                self.assertIn(said, text)

    def test_the_time_of_a_test_is_measured_and_a_slow_one_is_named(self):
        # Waiting takes no time of the processors, as on a computer that does other work.
        row = tool["measured"]("sleep 1.2", self.top, self.top, self.top / "log.txt", 600)
        self.assertEqual(row["exit"], 0)
        self.assertGreaterEqual(row["seconds"], 1.2)
        self.assertLess(row["cpu"], row["seconds"] - 1)
        # One that does not end is ended, with everything that it started. What is left of it would write into the pipe, which is closed when nobody has it any more.
        os.mkfifo(self.top / "pipe")
        pipe = os.open(self.top / "pipe", os.O_RDONLY | os.O_NONBLOCK)
        self.addCleanup(os.close, pipe)
        row = tool["measured"]("exec 9> pipe; (sleep 60; echo still here >&9) & wait", self.top, self.top, self.top / "log.txt", 0.1)
        self.assertEqual(row["exit"], -9)
        self.assertGreaterEqual(row["seconds"], 1)
        os.set_blocking(pipe, True)
        self.assertEqual(os.read(pipe, 10), b"")
        # A little too long is too long.
        used = types.SimpleNamespace(ru_utime=60, ru_stime=0.003, ru_maxrss=0)
        wait4 = os.wait4
        with unittest.mock.patch("os.wait4", lambda *of: (*wait4(*of)[:2], used)), unittest.mock.patch.dict(run_of.step.__globals__, time=types.SimpleNamespace(monotonic=iter((0, 60.003)).__next__)):
            row = tool["measured"]("true", self.top, self.top, self.top / "log.txt", 60)
        self.assertEqual((row["seconds"], row["cpu"]), (60.003, 60.003))
        # The rest must not depend on how busy this computer is, so here the times are made up.
        for cpu, late in ((0.3, False), (60.003, True)):
            self.instead(measured=lambda lines, tree, file, log, limit: dict(exit=int(file.read_text().split()[0]), seconds=61.5 if limit and "good" in file.name else 1, cpu=cpu, mb=1, instructions=None))
            status, text = self.run_entry()
            self.assertEqual((status, self.has_no_entry()), (int(late), late), text)
            if late:
                self.assertIn("1 of 4 tests: good/one (over its time)", text)
            else:
                self.assertIn("- good/one took 61.5 s by the clock, and the Arena allows 60 s. The processors worked on it for 0.3 s.", (self.work / "diesis.md").read_text())

    def test_a_declined_test_has_to_be_named_and_a_named_one_has_to_be_declined(self):
        self.write("arena/declined.json", '{"diesis": ["good/one"]}')
        self.commit()
        self.publish(TESTS | {"good/one": ("accept", 2)})
        self.assertEqual(self.run_entry()[0], 0)
        self.publish(TESTS)
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("arena/declined.json names", text)

    def test_the_answers_in_large_files_are_counted_again(self):
        """What is there has to be what was asked, whatever the other program says about it."""
        for name, fault, why in [
                ("accepted", "exit = 1", "SOMETHING WRONG IS ACCEPTED"), ("missing", "exit = 2", "not every answer"),
                ("no right one", "rows.pop()", "does not have its six answers"), ("another right one twice", "rows[-1] = rows[1]", "does not have its six answers"),
                ("wrong and accepted", "rows[0]['Exit'] = 0", "does not have its six answers"), ("both answers", "rows.append(dict(rows[0], Exit=0))", "does not have its six answers"),
                ("twice at one place", "for row in rows: row['At'] = row['At'] // 2", "six answers at three places"),
                ("other tests", "said['Tests'][0]['Sha256'] = ''", "other tests were put into"), ("fewer tests", "said['Tests'].pop()", "other tests were put into"),
                ("no test", "said['Tests'][0]['WhyNot'] = 'it is odd'", "no test was put into"), ("too small", "said['HostTerms'] = 1 << 20", "has to have more than 1,048,576")]:
            with self.subTest(name):
                self.fault(fault)
                status, text = self.run_entry()
                self.assertEqual((status, self.has_no_entry()), (1, True), text)
                self.assertIn("large: FAILED", text)
                self.assertIn(why, text)

    def test_the_numbers_name_what_was_not_put_in(self):
        self.publish(TESTS | {"bad/four": ("reject", 1)})
        self.fault("said['Tests'][1]['WhyNot'] = 'it has a Nat of its own'")
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        self.assertIn("- 1 wrong tests inside of `copies50`, a right export with 1,200,000 terms, each at three places: all rejected, and a right part of each accepted at the same place (6 runs). "
                      "Not put in: bad/four, because it has a Nat of its own.", (self.work / "diesis.md").read_text())

    def test_a_build_that_fails_ends_it(self):
        self.write("arena/diesis.yaml", ENTRY.replace("mkdir -p arena-bin .dotnet", "exit 3"))
        self.commit()
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("build: FAILED: exit status 3", text)
        self.assertNotIn("tests:", text)

    def wrong_texts(self, entry=ENTRY, evidence=EVIDENCE):
        self.write("arena/diesis.yaml", entry)
        self.write("arena/evidence.md", evidence)
        return "\n".join(tool["check_texts"](self.repo, ["diesis"]))

    def test_each_sentence_needs_something_that_is_there(self):
        self.assertEqual(self.wrong_texts(), "")
        self.assertIn("nothing about this sentence of diesis: It is fast.", self.wrong_texts(ENTRY.replace("reads a file.", "reads a file. It is fast.")))
        self.assertIn("no longer says: The checker reads a file.", self.wrong_texts(ENTRY.replace("reads a file", "reads a book")))
        self.assertIn("nothing is behind", self.wrong_texts(evidence=EVIDENCE.replace("[`read -r`](../checker.sh)", "We know it")))
        self.assertIn("../checker.sh has no read -x", self.wrong_texts(evidence=EVIDENCE.replace("read -r", "read -x")))
        self.assertIn("../gone.sh is not in the repository", self.wrong_texts(evidence=EVIDENCE.replace("../checker.sh", "../gone.sh")))
        self.assertIn("has no part what-it-did", self.wrong_texts(evidence=EVIDENCE.replace("what-it-does", "what-it-did")))
        self.assertIn("there is no step proof", self.wrong_texts(evidence=EVIDENCE.replace("step `large`", "steps `large` and `proof`")))
        self.assertIn("no step that measures it", self.wrong_texts(evidence=EVIDENCE.replace("Measured by step `large`", "[Notes](../notes.md)")))
        self.assertIn("has to be @REV@", self.wrong_texts(ENTRY.replace('rev: "@REV@"', 'rev: "1234567"')))

    def test_write_takes_over_a_changed_sentence_and_leaves_its_right_side_open(self):
        self.write("arena/diesis.yaml", ENTRY.replace("The checker reads a file.", "It reads. It checks."))
        wrong = "\n".join(tool["check_texts"](self.repo, ["diesis"], write=True))
        text = (self.repo / "arena/evidence.md").read_text()
        self.assertIn("| It reads. |  |\n| It checks. |  |\n", text)
        self.assertIn("| It was tried on @large-tests@ wrong exports in a file with @large-terms@ terms. | Measured by step `large` |", text)
        self.assertIn("nothing is behind 'It reads.'", wrong)
        self.assertIn("nothing is behind 'It checks.'", wrong)

    def test_our_own_texts_have_something_behind_each_sentence(self):
        self.assertEqual(tool["check_texts"](ROOT, tool["STEPS"]), [])

    def test_a_line_of_an_entry_that_is_not_understood_is_an_error(self):
        for text in [ENTRY + 'rev: "x"\n', ENTRY + "- item\n"]:
            with self.assertRaises(tool["Failed"]):
                tool["entry"](text)


if __name__ == "__main__":
    unittest.main()
