"""Checks that nothing goes to the Arena unless everything was checked for that very commit, with one and the same build."""

import contextlib
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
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
# A test file holds the status to answer with. What lies beside it comes first, so that a checker can change its mind about the same file.
CHECKER = 'read -r status _ < "$1"\n[ ! -e "$1.says" ] || read -r status < "$1.says"\nexit "$status"\n'
# Stands for .NET, and so for the program that puts files into large ones: it writes the report that this would give, or another one that a test asks for.
DOTNET = """#!/usr/bin/env python3
import hashlib, json, os, pathlib, sys
words, work = sys.argv[1:], pathlib.Path(os.environ["DOTNET_CLI_HOME"]).parent
option = lambda name: pathlib.Path(words[words.index(name) + 1])
if words[0] == "build":
    sys.exit()
with (work / "asked.txt").open("a") as file:
    file.write(("copies" if "--copies" in words else option("--large").stem) + " ")
if "--copies" in words:
    option("--to").write_text("large")
    sys.exit()
exit, every, host = 0, int(str(option("--part")).split("/")[1]), option("--large")
tests = [t for t in json.loads(pathlib.Path(words[-1]).read_text())["tests"] if t["outcome"] == "reject"][::every]
said = dict(LargeSha256=hashlib.sha256(host.read_bytes()).hexdigest(), HostTerms=1200000, Again=0,
            Tests=[dict(Name=t["name"], Sha256=t["sha256"], Key="of " + t["name"], WhyNot=None) for t in tests])
rows = [dict(Key="of " + t["name"], Place=place, What=what, At=at, Exit=exit_) for t in tests for at, place in enumerate(("beginning", "middle", "end")) for what, exit_ in (("wrong", 1), ("right", 0))]
if (work / "fault.py").exists():
    exec((work / "fault.py").read_text())
option("--report").write_text("".join(json.dumps(row) + "\\n" for row in rows))
option("--summary").write_text(json.dumps(said))
sys.exit(exit)
"""
TESTS = {"good/one": ("accept", 0), "bad/two": ("reject", 1), "init-prelude": ("accept", 0), "odd/three": ("either", 2)}


class Ready(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.top = Path(folder.name)
        self.repo, self.data, self.work = self.top / "repo", self.top / "data", self.top / "work"
        for name, text in {"arena/diesis.yaml": ENTRY, "arena/evidence.md": EVIDENCE, "arena/declined.json": '{"diesis": []}', "checker.sh": CHECKER, "dotnet.sh": DOTNET,
                           "notes.md": "# Notes\n\n## What it does\n", ".gitignore": "arena-bin\n.dotnet\n", "scripts/arena-ready.py": (ROOT / "scripts/arena-ready.py").read_text(),
                           "src/Diesis.Cli/Diesis.Cli.csproj": "<Project><PropertyGroup><Version>9.8.7</Version></PropertyGroup></Project>"}.items():
            self.write(name, text)
        self.write("scripts/arena-tests.py", 'import json\nSTATUSES = {"accept": (0,), "reject": (1,), "either": (0, 1, 2)}\n'
                   'def sync(data):\n    return json.loads((data / "current.json").read_text())\n')
        subprocess.run(["git", "init", "-q", "-b", "main"], cwd=self.repo, check=True)
        self.commit()
        self.publish(TESTS)
        # How many of the wrong ones go in, and where, is the same for the two entries of a test.
        self.addCleanup(tool["LARGE"].update, dict(tool["LARGE"]))
        run_of.step.__globals__["LARGE"]["diesis"] = ((50, 1, 1 << 20),)
        self.addCleanup(run_of.step.__globals__.update, {"STEPS": run_of.step.__globals__["STEPS"]})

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
        return self.call("run", "diesis", commit, "--data", self.data, "--work", work or self.work, "--source", self.repo, *more)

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
        entry.work, entry.log = self.work, self.top
        entry.done = dict(steps=dict(proof=dict(files=tool["sha"](tool["contents"](proofs)))))
        entry.fast = lambda: contextlib.nullcontext(types.SimpleNamespace(tree=self.repo, fields=dict(run=f"exec sh {fast}")))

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
        entry.work, entry.tree, entry.commit, entry.options = self.top / "work/diesis-largo", self.repo, self.head(), types.SimpleNamespace(fast=None)

        def fast(while_it_runs=lambda: None):
            with run_of.fast(entry) as found:
                while_it_runs()
                return found.tree

        with self.assertRaisesRegex(tool["Failed"], "has no build of the entry diesis"):
            fast()
        self.run_entry("--steps", "build")
        self.assertEqual(self.work / "diesis/src", fast())
        checker, runs = self.work / "diesis/src/arena-bin/checker", []
        # One that changes while it runs, and then one that is another from the beginning and does not run at all.
        for while_it_runs in (lambda: checker.write_text("exit 0\n"), lambda: runs.append("ran")):
            with self.assertRaisesRegex(tool["Failed"], "not without changes"):
                fast(while_it_runs)
        self.assertEqual(runs, [])
        entry.commit = "1" * 40
        with self.assertRaisesRegex(tool["Failed"], "has no build of 1111"):
            fast()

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

    def test_an_entry_is_made_only_when_every_step_has_passed(self):
        status, text = self.run_entry("--steps", "texts,build,tests")
        self.assertEqual(status, 1, text)
        self.assertIn("NOT ready: large", text)
        self.assertFalse((self.work / "diesis.yaml").exists())
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        self.assertEqual(text.count("passed before"), 3)

    def test_what_is_not_committed_is_not_looked_at(self):
        self.write("checker.sh", "exit 0\n")
        self.assertEqual(self.run_entry()[0], 0)
        self.assertEqual((self.work / "diesis/src/checker.sh").read_text(), CHECKER)

    def test_no_result_of_one_commit_counts_for_another(self):
        self.assertEqual(self.run_entry()[0], 0)
        self.write("notes.md", "# Notes\n\n## What it does\n\nMore.\n")
        self.commit()
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("Take an empty folder", text)
        self.assertEqual(self.run_entry(work=self.top / "again")[0], 0)

    def test_a_clone_that_was_changed_gives_no_entry_even_if_every_step_has_passed(self):
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        tree, moved = self.work / "diesis/src", self.top / "moved"

        def changes():
            checker = tree / "arena-bin/checker"
            yield "the program", checker, lambda: checker.write_text("exit 0\n")
            # The same size and the same times, so only the contents tell.
            yield "the program, with its times", checker, lambda: (said := checker.stat()) and (checker.write_text(CHECKER.replace("status", "sTatus")), os.utime(checker, ns=(said.st_atime_ns, said.st_mtime_ns)))
            yield "who may run it", checker, lambda: checker.chmod(0o700)
            yield "a link in its place", checker, lambda: (checker.rename(moved), checker.symlink_to(moved))
            runtime = tree / "arena-bin/runtime"
            yield "where a link leads", runtime, lambda: (runtime.unlink(), runtime.symlink_to(self.top))
            yield ".NET", tree / ".dotnet/dotnet", lambda: (tree / ".dotnet/dotnet").write_text("exit 0\n")
            yield "one more library", None, lambda: (tree / "arena-bin/more.dll").write_text("")
            yield "the script of the entry", tree / "checker.sh", lambda: (tree / "checker.sh").write_text("exit 0\n")
            project = tree / "src/Diesis.Cli/Diesis.Cli.csproj"
            yield "the version", project, lambda: project.write_text(project.read_text().replace("9.8.7", "9.9.9"))

        for name, file, change in changes():
            with self.subTest(name):
                before = file and (os.readlink(file) if file.is_symlink() else file.read_bytes(), file.stat())
                change()
                status, text = self.run_entry()
                self.assertEqual(status, 1, text)
                self.assertIn("not without changes", text)
                self.assertFalse((self.work / "diesis.yaml").exists() or (self.work / "diesis.md").exists())
                if file:
                    file.unlink()
                    if isinstance(before[0], str):
                        file.symlink_to(before[0])
                    else:
                        file.write_bytes(before[0])
                        file.chmod(before[1].st_mode)
                else:
                    (tree / "arena-bin/more.dll").unlink()
                # What was found with the right build counts again when it is back.
                status, text = self.run_entry()
                self.assertEqual((status, text.count("passed before")), (0, 4), text)

    def test_a_build_that_failed_is_not_finished_by_hand(self):
        self.write("arena/diesis.yaml", ENTRY.replace("chmod +x .dotnet/dotnet", "chmod +x .dotnet/dotnet; exit 3"))
        self.commit()
        self.run_entry()
        (self.work / "diesis/src/arena-bin/checker").write_text("exit 0\n")
        for steps in ((), ("--steps", "tests"), ("--steps", "large")):
            status, text = self.run_entry(*steps)
            self.assertEqual(status, 1, text)
            self.assertIn("this needs the step build" if steps else "build: FAILED", text)
        self.assertFalse((self.work / "diesis/src/arena-bin").exists())

    def test_the_checker_and_the_tests_stay_the_same_while_they_run(self):
        for name, more, why in [("itself", "echo >> \"$0\"\n", "was changed while it ran"), ("the test", "echo >> \"$1\"\n", "was changed while it ran")]:
            with self.subTest(name):
                self.write("checker.sh", more + CHECKER)
                self.commit()
                self.publish(TESTS)
                status, text = self.run_entry("--steps", "texts,build,tests", "--side-by-side", "1", work=self.top / name)
                self.assertEqual(status, 1, text)
                self.assertIn(why, text)
                self.assertEqual((self.top / name / "diesis/tests.jsonl").read_text(), "")

    def test_an_entry_is_checked_by_the_script_of_its_own_commit(self):
        self.write("scripts/arena-ready.py", "# another one\n")
        self.commit()
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("checked by the script of its own commit", text)

    def test_only_one_run_works_in_a_folder(self):
        self.run_entry("--steps", "build")
        with (self.work / "diesis/lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("another run is at work", text)
        self.assertEqual(self.run_entry()[0], 0)

    def test_a_folder_with_files_of_someone_else_is_not_taken(self):
        (self.work / "diesis/src").mkdir(parents=True)
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("has files and no results", text)

    def test_an_entry_of_an_earlier_time_does_not_stay_beside_a_failure(self):
        self.assertEqual(self.run_entry()[0], 0)
        for file in ("diesis.yaml", "diesis.md"):
            self.assertTrue((self.work / file).exists())
        self.publish(TESTS, ["bad/four"])
        self.assertEqual(self.run_entry()[0], 1)
        for file in ("diesis.yaml", "diesis.md"):
            self.assertFalse((self.work / file).exists())

    def test_the_build_gets_nothing_of_ours(self):
        # The build takes every variable for a property of its projects, and reads files in the folders above.
        self.write("arena/diesis.yaml", ENTRY.replace("mkdir -p", "env > ../env.txt; mkdir -p"))
        self.commit()
        with unittest.mock.patch.dict(os.environ, LeanVersion="4.37.0", DIESIS_X="1", DOTNET_TieredPGO="0", MSBUILDX="1", CORECLR_X="1", GIT_DIR=str(self.top)):
            status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        found = {line.split("=")[0] for line in (self.work / "diesis/env.txt").read_text().splitlines()}
        self.assertEqual(found - set(tool["KEPT"]) - {"PWD", "SHLVL", "_", "OLDPWD"}, set())
        (self.top / "Directory.Build.rsp").write_text("-p:LeanVersion=4.37.0")
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("the build would read Directory.Build.rsp", text)

    def test_every_step_is_about_the_tests_of_the_first_one(self):
        self.assertEqual(self.run_entry()[0], 0)
        self.publish(TESTS, revision="1" * 40)  # a later run of the Arena with the same tests
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        self.assertIn("revision 00000000", (self.work / "diesis.md").read_text())
        for name, tests in [("bad/four", TESTS | {"bad/four": ("reject", 0)}), ("good/one", TESTS | {"good/one": ("either", 0)}), ("bad/two", TESTS | {"bad/two": ("reject", 7)}),
                            ("odd/three", {k: v for k, v in TESTS.items() if k != "odd/three"})]:
            with self.subTest(name):
                self.publish(tests)
                status, text = self.run_entry()
                self.assertEqual(status, 1, text)
                self.assertIn(f"the Arena has other tests than at the first step: {name}.", text)
                self.assertFalse((self.work / "diesis.yaml").exists())
        self.publish(TESTS)
        (self.work / "diesis/arena.json").write_text((self.data / "current.json").read_text())
        status, text = self.run_entry()
        self.assertIn("is not the list of the first time", text)

    def test_the_arena_is_asked_again_before_the_entry_is_written(self):
        later = json.dumps(dict(revision="1" * 40, missing=["bad/four"], tests=[]))
        self.run_entry("--steps", "texts,build,tests")
        (self.work / "diesis/fault.py").write_text(f"pathlib.Path({str(self.data / 'current.json')!r}).write_text({later!r})")
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("large: passed", text)
        self.assertIn("tests that are not here: bad/four", text)
        self.assertFalse((self.work / "diesis.yaml").exists())

    def test_a_test_whose_file_is_another_one_is_not_run(self):
        self.write("checker.sh", 'printf x >> "$1.ran"\n' + CHECKER)
        self.commit()
        (self.data / "bad-two.ndjson").write_text("1 something else\n")
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("is not the test bad/two of the Arena", text)
        self.assertNotIn("bad-two", self.counted())

    def test_a_large_file_that_was_chosen_stays_chosen(self):
        host = self.top / "library.ndjson"
        status, text = self.run_entry("--largest", host)
        self.assertEqual(status, 1, text)
        self.assertIn("library.ndjson is not there", text)
        host.write_text("large, too")
        status, text = self.run_entry("--largest", host)
        self.assertEqual(status, 0, text)
        self.assertIn("inside of `library`", (self.work / "diesis.md").read_text())
        asked = self.work / "diesis/asked.txt"
        self.assertEqual(asked.read_text(), "copies copies50 library ")
        # It need not be named again, and is not forgotten.
        self.assertEqual(self.run_entry()[0], 0)
        self.assertEqual(asked.read_text(), "copies copies50 library ")
        self.assertIn("inside of `library`", (self.work / "diesis.md").read_text())
        for text_of_it, why in [("another", "is another file than the one that was chosen"), (None, "is not there")]:
            host.unlink()
            if text_of_it:
                host.write_text(text_of_it)
            status, text = self.run_entry()
            self.assertEqual(status, 1, text)
            self.assertIn(why, text)
        host.write_text("large, too")
        # One more, so the step is not done.
        more = self.top / "more.ndjson"
        more.write_text("large as well")
        status, text = self.run_entry("--largest", more, "--steps", "tests")
        self.assertIn("NOT ready: large", text)
        self.assertEqual(self.run_entry()[0], 0)
        self.assertEqual(asked.read_text(), "copies copies50 library copies50 library more ")
        (self.top / "again").mkdir()
        (self.top / "again/more.ndjson").write_text("")
        self.assertIn("the same name", self.run_entry("--largest", self.top / "again/more.ndjson")[1])

    def test_a_large_file_of_copies_that_was_changed_is_made_again(self):
        self.run_entry("--steps", "texts,build,tests")
        (self.work / "diesis/large").mkdir()
        (self.work / "diesis/large/copies50.ndjson").write_text("half of it")
        self.assertEqual(self.run_entry()[0], 0)
        self.assertEqual((self.work / "diesis/large/copies50.ndjson").read_text(), "large")

    def test_a_wrong_answer_a_missing_test_and_an_unexpected_decline_fail(self):
        for name, tests, missing, said in [
                ("accepts", TESTS | {"bad/two": ("reject", 0)}, (), "bad/two (exit 0)"), ("rejects", TESTS | {"good/one": ("accept", 1)}, (), "good/one (exit 1)"),
                ("declines", TESTS | {"good/one": ("accept", 2)}, (), "good/one (exit 2)"), ("breaks", TESTS | {"odd/three": ("either", 70)}, (), "odd/three (exit 70)"),
                ("lacks", TESTS, ["bad/four"], "bad/four")]:
            with self.subTest(name):
                self.publish(tests, missing)
                status, text = self.run_entry(work=self.top / name)
                self.assertEqual(status, 1, text)
                self.assertIn("tests: FAILED", text)
                self.assertIn(said, text)

    def counted(self):
        """How often the checker has run on each test, from a checker that writes it down."""
        return {path.name.removesuffix(".ndjson.ran"): len(path.read_text()) for path in self.data.glob("*.ran")}

    def says(self, name, status=None):
        file = self.data / (name.replace("/", "-") + ".ndjson.says")
        file.unlink(missing_ok=True) if status is None else file.write_text(f"{status}\n")

    def test_tests_that_were_cut_off_go_on_and_say_so(self):
        self.write("checker.sh", 'printf x >> "$1.ran"\n' + CHECKER)
        self.commit()
        self.says("good/one", 137)
        status, text = self.run_entry("--steps", "texts,build,tests")
        self.assertIn("good/one (exit 137)", text)
        kept = self.work / "diesis/tests.jsonl"
        kept.write_text(kept.read_text() + '{"name": "good/o')
        self.says("good/one")
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        self.assertEqual(self.counted(), {"good-one": 2, "bad-two": 1, "init-prelude": 1, "odd-three": 1})
        self.assertIn("good/one gave no answer at first and ran again: exit 137 after", (self.work / "diesis.md").read_text())
        found = json.loads((self.work / "diesis/ready.json").read_text())["steps"]["tests"]
        self.assertEqual((found["tests"], list(found["again"])), (4, ["good/one"]))

    def test_a_test_that_took_longer_by_the_clock_than_it_may_is_named(self):
        # Waiting takes no time of the processors, as on a computer that does other work.
        self.write("checker.sh", 'case "$1" in *good-one*) sleep 1.2 ;; esac\n' + CHECKER)
        self.commit()
        self.run_entry("--steps", "texts,build,tests")
        state, kept = self.work / "diesis/ready.json", self.work / "diesis/tests.jsonl"
        rows = [json.loads(line) for line in kept.read_text().splitlines()]
        row = next(row for row in rows if row["name"] == "good/one")
        self.assertGreaterEqual(row["seconds"], 1.2)
        self.assertLess(row["cpu"], row["seconds"] - 1)
        # The rest must not depend on how busy this computer is. So the time is written down here, and the command goes on from there.
        row["seconds"] = 61.5
        kept.write_text("".join(json.dumps(row) + "\n" for row in rows))
        done = json.loads(state.read_text())
        del done["steps"]["tests"]
        state.write_text(json.dumps(done))
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        self.assertRegex((self.work / "diesis.md").read_text(), r"- good/one took 61\.5 s by the clock, and the Arena allows 60 s\. The processors worked on it for [\d.]+ s\.")

    def test_a_wrong_answer_is_not_asked_for_again(self):
        self.write("checker.sh", 'printf x >> "$1.ran"\n' + CHECKER)
        self.commit()
        for name, answer in [("bad/two", 0), ("good/one", 1)]:
            with self.subTest(name):
                work = self.top / name.replace("/", "-")
                self.says(name, answer)
                self.run_entry(work=work)
                self.says(name)
                before = self.counted()
                status, text = self.run_entry(work=work)
                self.assertEqual(status, 1, text)
                self.assertIn(f"1 of 4 tests: {name} (exit {answer})", text)
                self.assertEqual(self.counted(), before)

    def test_no_result_of_another_build_or_another_test_counts(self):
        self.write("checker.sh", 'printf x >> "$1.ran"\n' + CHECKER)
        self.commit()
        self.run_entry("--steps", "texts,build,tests")
        state, kept = self.work / "diesis/ready.json", self.work / "diesis/tests.jsonl"
        rows = {row["name"]: row for row in map(json.loads, kept.read_text().splitlines())}
        rows["good/one"]["built"] = rows["bad/two"]["sha256"] = "0" * 64
        rows["odd/three"]["timeout"] = 50
        kept.write_text("".join(json.dumps(row) + "\n" for row in rows.values()))
        done = json.loads(state.read_text())
        del done["steps"]["tests"]
        state.write_text(json.dumps(done))
        self.run_entry("--steps", "tests")
        self.assertEqual(self.counted(), {"good-one": 2, "bad-two": 2, "init-prelude": 1, "odd-three": 2})
        # A result that says itself that it is about another build or another list does not count either.
        for key in ("clone", "arena"):
            done = json.loads(state.read_text())
            done["steps"]["tests"]["of"][key] = "0" * 64
            state.write_text(json.dumps(done))
            status, text = self.run_entry("--steps", "texts,build,large")
            self.assertEqual(status, 1, text)
            self.assertIn("NOT ready: tests", text)

    def test_a_declined_test_has_to_be_named_and_a_named_one_has_to_be_declined(self):
        self.write("arena/declined.json", '{"diesis": ["good/one"]}')
        self.commit()
        self.publish(TESTS | {"good/one": ("accept", 2)})
        self.assertEqual(self.run_entry(work=self.top / "one")[0], 0)
        self.publish(TESTS)
        status, text = self.run_entry(work=self.top / "two")
        self.assertEqual(status, 1, text)
        self.assertIn("arena/declined.json names", text)

    def test_the_answers_in_large_files_are_counted_again(self):
        """What is there has to be what was asked, whatever the other program says about it."""
        self.run_entry("--steps", "texts,build,tests")
        for name, fault, why in [
                ("accepted", "exit = 1", "SOMETHING WRONG IS ACCEPTED"), ("missing", "exit = 2", "not every answer"),
                ("no right one", "rows.pop()", "does not have its six answers"), ("another right one twice", "rows[-1] = rows[1]", "does not have its six answers"),
                ("wrong and accepted", "rows[0]['Exit'] = 0", "does not have its six answers"), ("both answers", "rows.append(dict(rows[0], Exit=0))", "does not have its six answers"),
                ("of another key", "rows[0]['Key'] = 'of an older build'", "does not have its six answers"), ("twice at one place", "for row in rows: row['At'] = row['At'] // 2", "six answers at three places"),
                ("other tests", "said['Tests'][0]['Sha256'] = ''", "other tests were put into"), ("fewer tests", "said['Tests'].pop()", "other tests were put into"),
                ("no test", "said['Tests'][0]['WhyNot'] = 'it is odd'", "no test was put into"), ("too small", "said['HostTerms'] = 1 << 20", "has to have more than 1,048,576"),
                ("another large file", "said['LargeSha256'] = ''", "was changed while"), ("a changed large file", "host.write_text('other')", "was changed while")]:
            with self.subTest(name):
                (self.work / "diesis/fault.py").write_text(fault)
                status, text = self.run_entry()
                self.assertEqual(status, 1, text)
                self.assertIn("large: FAILED", text)
                self.assertIn(why, text)
        (self.work / "diesis/fault.py").unlink()
        self.assertEqual(self.run_entry()[0], 0)

    def test_the_numbers_name_what_ran_again_and_what_was_not_put_in(self):
        self.publish(TESTS | {"bad/four": ("reject", 1)})
        self.run_entry("--steps", "texts,build,tests")
        (self.work / "diesis/fault.py").write_text("said['Tests'][1]['WhyNot'] = 'it has a Nat of its own'; said['Again'] = 1; rows.append(dict(rows[0], Exit=137))")
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        self.assertIn("- 1 wrong tests inside of `copies50`, a right export with 1,200,000 terms, each at three places: all rejected, and a right part of each accepted at the same place (6 runs). "
                      "Runs that gave no answer at first and ran again: 1. Not put in: bad/four, because it has a Nat of its own.", (self.work / "diesis.md").read_text())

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
