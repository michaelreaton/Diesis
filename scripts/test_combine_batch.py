"""Run with python3 -B scripts/test_combine_batch.py."""

import difflib
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

tool = runpy.run_path(str(Path(__file__).with_name("combine-batch.py")))
trace = tool["trace"]


def edit(name, before, after):
    return "".join(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                                        "a/src/" + name, "b/src/" + name))


class CombineTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = self.root / "combined"
        self.old = "a\nb\nc\nd\ne\nf\ng\nh\ni\n"
        self.orig = {"one": self.old, "two": "initial\n"}

    def snapshot(self, base, revision):
        (base / "src").mkdir()
        for name, value in self.orig.items():
            (base / "src" / name).write_text(value)
        return dict(revision=revision, source=trace["fingerprint"](base))

    def combine(self, *texts, salvage=False, base_patch=None, by_edit=False):
        paths = []
        for i, text in enumerate(texts):
            p = self.root / f"{i}.diff"
            p.write_text(text)
            paths.append(p)
        with patch.dict(trace, snapshot=self.snapshot):
            plan = tool["combine"](self.out, paths, "rev", salvage, base_patch, by_edit)
        self.assertEqual([p.read_bytes().decode() for p in paths], list(texts))
        self.assertEqual(json.loads((self.out / "plan.json").read_text()), plan)
        return plan

    def test_merge_on_common_patch_exports_only_the_next_delta(self):
        base = self.root / "base.diff"
        base.write_text(edit("two", "initial\n", "shared\n"))
        plan = self.combine(edit("one", self.old, "next\n"),
                            edit("two", "shared\n", "final\n"), base_patch=base)
        self.assertEqual(plan["base_patch"]["sha256"], hashlib.sha256(base.read_bytes()).hexdigest())
        self.snapshot(self.root, "rev")
        for path in [base, self.out / "combined.diff"]:
            subprocess.run(["git", "apply", "--no-index", path], cwd=self.root, check=True)
        self.assertEqual((self.root / "src/one").read_text(), "next\n")
        self.assertEqual((self.root / "src/two").read_text(), "final\n")

    def test_edit_omissions_rebuild_adjacent_changes_and_preserve_other_files(self):
        base = self.root / "base.diff"
        base.write_text(edit("two", "initial\n", "shared\n"))
        new = "A\nB\nc\nd\ne\nf\ng\nh\ni\nextra\n"
        change = edit("one", self.old, new) + edit("two", "shared\n", "final\n")
        plan = self.combine(change, base_patch=base, by_edit=True)
        self.assertEqual(len(plan["edits"]), 4)
        for (name, meta), (one, two) in zip(plan["edits"].items(), [
                (new.replace("A", "a"), "final\n"), (new.replace("B", "b"), "final\n"),
                (new.removesuffix("extra\n"), "final\n"), (new, "shared\n")], strict=True):
            source = self.root / name
            source.mkdir()
            self.snapshot(source, "rev")
            patch = self.out / "edits" / name
            self.assertEqual(meta["sha256"], hashlib.sha256(patch.read_bytes()).hexdigest())
            for delta in (base, patch):
                subprocess.run(["git", "apply", "--no-index", delta], cwd=source, check=True)
            self.assertEqual((source / "src/one").read_text(), one)
            self.assertEqual((source / "src/two").read_text(), two)

    def test_single_edit_uses_reference_as_omission(self):
        plan = self.combine(edit("one", self.old, self.old[2:]), by_edit=True)
        self.assertEqual(list(plan["edits"].values()), [{"file": "src/one -1,1 +0,0", "sha256": None}])
        self.assertEqual(list((self.out / "edits").iterdir()), [])

    def test_git_line_numbers_count_only_lf(self):
        self.orig["one"] = "a\rb\nc\nd\n"
        delta = "--- a/src/one\n+++ b/src/one\n@@ -1,3 +1,3 @@\n a\rb\n-c\n-d\n+C\n+D\n"
        plan = self.combine(delta, by_edit=True)
        for name, expected in zip(plan["edits"], [b"a\rb\nc\nD\n", b"a\rb\nC\nd\n"], strict=True):
            source = self.root / name
            source.mkdir()
            self.snapshot(source, "rev")
            subprocess.run(["git", "apply", "--no-index", self.out / "edits" / name], cwd=source, check=True)
            self.assertEqual((source / "src/one").read_bytes(), expected)

    def test_new_and_deleted_files_are_atomic_edits(self):
        add = "--- /dev/null\n+++ b/src/new\n@@ -0,0 +1,2 @@\n+added\n+more\n"
        delete = "--- a/src/two\n+++ /dev/null\n@@ -1 +0,0 @@\n-initial\n"
        plan = self.combine(add + delete, by_edit=True)
        self.assertEqual([r["file"] for r in plan["edits"].values()], ["src/new", "src/two"])
        for name, row in plan["edits"].items():
            source = self.root / name
            source.mkdir()
            self.snapshot(source, "rev")
            subprocess.run(["git", "apply", "--no-index", self.out / "edits" / name], cwd=source, check=True)
            self.assertEqual((source / "src/two").exists(), row["file"] == "src/two")
            self.assertEqual((source / "src/new").exists(), row["file"] == "src/two")

    def test_same_file_merge_duplicate_conflict_and_independent_edit(self):
        first = edit("one", self.old, self.old.replace("a", "A"))
        second = edit("one", self.old, self.old.replace("i", "I"))
        third = edit("one", self.old, self.old.replace("a", "X")) + edit("two", "initial\n", "final\n")
        plan = self.combine(first, first, second, third, salvage=True)
        self.assertEqual([r["actions"]["src/one"] for r in plan["inputs"]],
                         ["take", "duplicate", "merge", "conflict"])
        self.assertEqual(plan["inputs"][-1]["actions"]["src/two"], "take")
        self.assertEqual(len(plan["parts"]), 2)
        raw = b"".join((self.out / "parts" / name).read_bytes() for name in plan["parts"])
        self.assertEqual(raw, (self.out / "combined.diff").read_bytes())
        self.assertEqual(hashlib.sha256(raw).hexdigest(), plan["sha256"])
        self.snapshot(self.root, "rev")
        subprocess.run(["git", "apply", "--no-index", "-"], input=raw, cwd=self.root, check=True)
        self.assertEqual((self.root / "src/one").read_text(), self.old.replace("i", "I").replace("a", "A"))
        self.assertEqual((self.root / "src/two").read_text(), "final\n")

    def test_default_withholds_dependent_changes_on_conflict(self):
        first = edit("one", self.old, "winner\n")
        second = edit("one", self.old, "helper\n") + edit("two", "initial\n", "call helper\n")
        plan = self.combine(first, second)
        self.assertEqual(plan["inputs"][1]["actions"], {"src/one": "conflict", "src/two": "withheld"})
        self.assertEqual([p["file"] for p in plan["parts"].values()], ["src/one"])

    def test_add_delete_and_conflicting_modification(self):
        add = "--- /dev/null\n+++ b/src/new\n@@ -0,0 +1 @@\n+added\n"
        delete = "--- a/src/two\n+++ /dev/null\n@@ -1 +0,0 @@\n-initial\n"
        plan = self.combine(add + delete, edit("two", "initial\n", "changed\n"))
        self.assertEqual(plan["inputs"][1]["actions"]["src/two"], "conflict")
        self.assertEqual({r["file"] for r in plan["parts"].values()}, {"src/new", "src/two"})

    def test_invalid_or_out_of_scope_patch_has_no_output(self):
        first = edit("two", "initial\n", "changed\n")
        with self.assertRaisesRegex(ValueError, "independently"):
            self.combine(first, edit("two", "changed\n", "other\n"))
        self.assertFalse(self.out.exists())
        with self.assertRaisesRegex(ValueError, "Outside build"):
            self.combine("--- /dev/null\n+++ b/other\n@@ -0,0 +1 @@\n+extra\n")
        self.assertFalse(self.out.exists())


if __name__ == "__main__":
    unittest.main()
