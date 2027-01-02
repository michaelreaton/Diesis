"""Checks that nothing goes to the Arena unless everything was checked for that very commit."""

import contextlib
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
CHECKER = 'read -r status _ < "$1"\nexit "$status"\n'  # a test file holds the status to answer with
# Stands for .NET: it builds nothing, and writes the report that the large files would give.
DOTNET = """#!/bin/sh
case "$*" in
  build*) exit 0 ;;
  *--copies*) for last; do :; done; echo large > "$last" ;;
  *) while [ $# -gt 0 ]; do [ "$1" = --report ] && report=$2; shift; done
     for place in beginning middle end; do
       echo '{"Test":"bad/two","Place":"'$place'","What":"wrong","Exit":1,"Terms":1200000}'
       echo '{"Test":"bad/two","Place":"'$place'","What":"right","Exit":0,"Terms":1200000}'
     done > "$report"
     [ -e answer ] && exit "$(cat answer)"; exit 0 ;;
esac
"""
TESTS = {"good/one": ("accept", 0), "bad/two": ("reject", 1), "init-prelude": ("accept", 0), "odd/three": ("either", 2)}


class Ready(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.top = Path(folder.name)
        self.repo, self.data, self.work = self.top / "repo", self.top / "data", self.top / "work"
        for name, text in {"arena/diesis.yaml": ENTRY, "arena/evidence.md": EVIDENCE, "arena/declined.json": '{"diesis": []}', "checker.sh": CHECKER, "dotnet.sh": DOTNET,
                           "notes.md": "# Notes\n\n## What it does\n", ".gitignore": "arena-bin\n.dotnet\n",
                           "src/Diesis.Cli/Diesis.Cli.csproj": "<Project><PropertyGroup><Version>9.8.7</Version></PropertyGroup></Project>"}.items():
            self.write(name, text)
        self.write("scripts/arena-tests.py", 'import json\nSTATUSES = {"accept": (0,), "reject": (1,), "either": (0, 1, 2)}\n'
                   'def sync(data):\n    said = json.loads((data / "current.json").read_text())\n    return said["tests"], said["missing"]\n')
        subprocess.run(["git", "init", "-q", "-b", "main"], cwd=self.repo, check=True)
        self.commit()
        self.publish(TESTS)
        # How many of the wrong ones go in, and where, is the same for the two entries of a test.
        self.addCleanup(tool["LARGE"].update, dict(tool["LARGE"]))
        run_of.step.__globals__["LARGE"]["diesis"] = ((50, 1),)
        self.addCleanup(run_of.step.__globals__.update, {"STEPS": run_of.step.__globals__["STEPS"]})

    def write(self, name, text):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def commit(self):
        subprocess.run(["git", "add", "-A"], cwd=self.repo, check=True)
        subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.com", "commit", "-q", "-m", "a"], cwd=self.repo, check=True)

    def publish(self, tests, missing=()):
        self.data.mkdir(exist_ok=True)
        rows = []
        for name, (outcome, status) in tests.items():
            path = self.data / (name.replace("/", "-") + ".ndjson")
            path.write_text(f"{status} {name}\n")
            rows.append(dict(name=name, outcome=outcome, path=str(path), **({} if name == "init-prelude" else {"timeout": 60})))
        (self.data / "current.json").write_text(json.dumps(dict(revision="0" * 40, tests=rows, missing=list(missing))))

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
        names = " ".join(tool["THEOREMS"])
        programs = {"elan": f"echo {bin}/lean", "lake": 'shift; exec "$@"', "leanexport": "echo export", "con-leche": "exit 0", "nanoda_bin": f"echo {names}"}
        for name, text in programs.items():
            (bin / name).write_text(f"#!/bin/sh\n{text}\n")
            (bin / name).chmod(0o755)
        self.write("scripts/arena-check.sh", 'exit "$(cat answer)"\n')
        self.write("answer", "0")
        entry = types.SimpleNamespace(work=self.work, tree=self.repo, log=self.top, options=types.SimpleNamespace(fast=None))

        def second():
            with unittest.mock.patch.dict(os.environ, PATH=f"{bin}:{os.environ['PATH']}"), contextlib.redirect_stdout(io.StringIO()):
                return run_of.second(entry)

        self.assertEqual(["Diesis", "con-leche", "nanoda"], list(second()["checkers"]))
        for file, text, why in (("answer", "1", "Diesis did not accept"), ("../bin/con-leche", "#!/bin/sh\nexit 2\n", "con-leche did not accept"), ("../bin/nanoda_bin", "#!/bin/sh\n", "does not have Allegro")):
            path = self.repo / file
            right = path.read_text()
            path.write_text(text)
            with self.assertRaisesRegex(tool["Failed"], why):
                second()
            path.write_text(right)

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

    def test_a_clone_that_was_changed_is_not_run(self):
        self.run_entry("--steps", "build")
        (self.work / "diesis/src/checker.sh").write_text("exit 0\n")
        status, text = self.run_entry()
        self.assertEqual(status, 1, text)
        self.assertIn("without changes", text)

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

    def test_tests_that_were_cut_off_go_on_and_say_so(self):
        self.write("checker.sh", 'printf x >> "$1.ran"\n' + CHECKER)
        self.commit()
        self.publish(TESTS | {"good/one": ("accept", 137)})
        status, text = self.run_entry("--steps", "texts,build,tests")
        self.assertIn("good/one (exit 137)", text)
        kept = self.work / "diesis/tests.jsonl"
        kept.write_text(kept.read_text() + '{"name": "good/o')
        self.publish(TESTS)
        status, text = self.run_entry()
        self.assertEqual(status, 0, text)
        self.assertEqual(self.counted(), {"good-one": 2, "bad-two": 1, "init-prelude": 1, "odd-three": 1})
        self.assertIn("good/one gave no answer at first and ran again: exit 137 after", (self.work / "diesis.md").read_text())
        found = json.loads((self.work / "diesis/ready.json").read_text())["steps"]["tests"]
        self.assertEqual((found["tests"], list(found["again"])), (4, ["good/one"]))

    def test_a_wrong_answer_is_not_asked_for_again(self):
        self.write("checker.sh", 'printf x >> "$1.ran"\n' + CHECKER)
        self.commit()
        for name, tests in [("accepts", TESTS | {"bad/two": ("reject", 0)}), ("rejects", TESTS | {"good/one": ("accept", 1)})]:
            with self.subTest(name):
                self.publish(tests)
                self.run_entry(work=self.top / name)
                self.publish(TESTS)
                before = self.counted()
                status, text = self.run_entry(work=self.top / name)
                self.assertEqual(status, 1, text)
                self.assertIn("1 of 4 tests: " + ("bad/two (exit 0)" if name == "accepts" else "good/one (exit 1)"), text)
                self.assertEqual(self.counted(), before)

    def test_no_result_of_another_build_or_another_test_counts(self):
        self.write("checker.sh", 'printf x >> "$1.ran"\n' + CHECKER)
        self.commit()
        self.publish(TESTS | {"good/one": ("accept", 137)})
        self.run_entry("--steps", "texts,build,tests")
        self.publish(TESTS)
        rows = json.loads((self.data / "current.json").read_text())
        rows["tests"][1]["timeout"] = 50
        (self.data / "current.json").write_text(json.dumps(rows))
        self.run_entry("--steps", "tests", "--side-by-side", "1")
        self.assertEqual(self.counted(), {"good-one": 2, "bad-two": 2, "init-prelude": 1, "odd-three": 1})
        state = json.loads((self.work / "diesis/ready.json").read_text())
        del state["steps"]["tests"]
        (self.work / "diesis/ready.json").write_text(json.dumps(state))
        with (self.work / "diesis/src/arena-bin/checker").open("a") as file:
            file.write("# another one\n")
        self.run_entry("--steps", "tests")
        self.assertEqual(self.counted(), {"good-one": 3, "bad-two": 3, "init-prelude": 2, "odd-three": 2})

    def test_a_declined_test_has_to_be_named_and_a_named_one_has_to_be_declined(self):
        self.write("arena/declined.json", '{"diesis": ["good/one"]}')
        self.commit()
        self.publish(TESTS | {"good/one": ("accept", 2)})
        self.assertEqual(self.run_entry(work=self.top / "one")[0], 0)
        self.publish(TESTS)
        status, text = self.run_entry(work=self.top / "two")
        self.assertEqual(status, 1, text)
        self.assertIn("arena/declined.json names", text)

    def test_a_wrong_file_that_is_accepted_inside_of_a_large_one_fails(self):
        for answer, said in [(1, "SOMETHING WRONG IS ACCEPTED"), (2, "not every answer")]:
            self.run_entry("--steps", "build", work=self.top / str(answer))
            # Not a file of the repository, so the clone is still the commit.
            (self.top / str(answer) / "diesis/src/.git/info/exclude").write_text("answer\n")
            (self.top / str(answer) / "diesis/src/answer").write_text(str(answer))
            (self.top / str(answer) / "diesis/src/.dotnet/dotnet").write_text(DOTNET.replace("-e answer", f"-e '{self.top}/{answer}/diesis/src/answer'").replace("cat answer", f"cat '{self.top}/{answer}/diesis/src/answer'"))
            status, text = self.run_entry(work=self.top / str(answer))
            self.assertEqual(status, 1, text)
            self.assertIn(said, text)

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
