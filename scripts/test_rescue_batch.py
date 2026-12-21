"""Check private three-way patch recovery against real Git objects."""

from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

rescue = runpy.run_path(str(Path(__file__).with_name("rescue-batch.py")))


class RescueTests(unittest.TestCase):
    def test_survey_links_fragments_across_conflicts_without_applying_them(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            path = root / "src/A.cs"
            before = b"shifted\nhello\nold\nbye\n#if !DIESIS_V5\nlegacy\n#endif\n"
            path.write_bytes(before)
            header = b"--- a/src/A.cs\told\n+++ b/src/A.cs\tnew\n"
            fragment = b"@@ -1,3 +1,3 @@ method\n hello\n-old\n+new\n bye\n"
            first = header + fragment + b"@@ -7 +7 @@\n-absent\n+conflict\n"
            second = header + fragment + b"@@ -9 +9 @@\n-legacy\n+other\n"
            changes = {rescue["sha"](raw): (raw, [n]) for n, raw in enumerate((first, second))}
            report = rescue["survey"](root, changes)
            self.assertEqual(report["states"], {"matched": 3, "unmatched": 1})
            a, b = report["trials"]
            self.assertEqual(a["fragments"], b["fragments"][:1])
            self.assertEqual(b["origins"], [1])
            match, inactive = (report["fragments"][k] for k in b["fragments"])
            self.assertEqual((match["line"], match["v5"]), (2, "changed"))
            self.assertEqual(inactive["v5"], "same")
            self.assertEqual(path.read_bytes(), before)
            self.assertEqual(list(root.iterdir()), [root / "src"])

    def test_survey_rejects_ambiguous_incomplete_and_outside_edits(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            (root / "src/A.cs").write_bytes(b"same\nsame\n  suffix\nother\n")
            raw = (b"--- a/src/A.cs\n+++ b/src/A.cs\n@@ -1 +1 @@\n-same\n+x\n"
                   b"@@ -3 +3 @@\n-suffix\n+y\n@@ -4,2 +4 @@\n-other\n+z\n"
                   b"--- a/src/../A.cs\n+++ b/src/../A.cs\n@@ -1 +1 @@\n-other\n+z\n")
            report = rescue["survey"](root, {rescue["sha"](raw): (raw, [])})
            self.assertEqual(report["states"], dict(ambiguous=1, unmatched=1, unsupported=1, missing_file=1))
            self.assertEqual(report["fragments"], {})
            with self.assertRaisesRegex(ValueError, "Changed input"):
                rescue["survey"](root, {"wrong": (raw, [])})

    def test_v5_hint_follows_nested_guards_and_inherited_defines(self):
        hint = rescue["v5_hint"]
        source = (b"#if !DIESIS_V5\nold\n#elif DIESIS_V3\n#if DIESIS_V5 && DIESIS_GRAPH\n"
                  b"current\n#else\nother\n#endif\n#elif DIESIS_V2\nunused\n#endif\n")
        self.assertEqual(hint(source, b"current\n"), "same")
        self.assertEqual(hint(source, source.replace(b"current", b"edit")), "changed")
        self.assertEqual(hint(source, source.replace(b"!DIESIS_V5", b"DIESIS_V5")), "changed")
        for extra in (b"#if CUSTOM\n#endif\n", b"#define EXTRA\n", b"#if DIESIS_V5\n", b"#else\n"):
            self.assertEqual(hint(source, extra + source), "unknown")

    def test_recovery_marks_a_legacy_only_edit_without_hiding_the_patch(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, output = (Path(tmp) / n for n in ("source", "out"))
            (source / "src").mkdir(parents=True)
            text = "#if DIESIS_V5\ncurrent\n#else\nold\n#endif\n"
            (source / "src/Example.cs").write_text(text)
            raw = (b"--- a/src/Example.cs\n+++ b/src/Example.cs\n@@ -1,5 +1,5 @@\n"
                   b" #if DIESIS_V5\n current\n #else\n-old\n+edit\n #endif\n")
            result = rescue["recover"](source, output, {rescue["sha"](raw): (raw, [])}, Path(__file__).parent)
            row, = result["trials"]
            self.assertEqual(row["v5_lines"], {"src/Example.cs": "same"})
            self.assertTrue((output / row["patch"]).is_file())
            self.assertEqual((source / "src/Example.cs").read_text(), text)

    def test_recovers_complete_patch_and_never_exports_conflicting_subset(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            original, source, out = (root / n for n in ("old", "new", "out"))
            original.mkdir()

            def git(*args):
                return subprocess.check_output(["git", *args], cwd=original)

            git("init", "-q", "--template=")
            (original / "src").mkdir()
            before = "one\ntwo\nthree\nfour\nfive\nsix\nseven\neight\nnine\n"
            first = original / "src/one"
            first.write_text(before)
            (original / "src/two").write_text("original\n")
            git("add", "src")
            first.write_text(before.replace("four", "FOUR"))
            changed = git("diff", "--full-index")
            first.write_text(before.replace("one", "ONE"))
            (original / "src/two").write_text("second\n")
            conflict = git("diff", "--full-index")
            direct = git("diff", "--full-index", "--", "src/two")
            unsafe = b"--- /dev/null\n+++ b/other\n@@ -0,0 +1 @@\n+extra\n"
            index = git("ls-files", "--stage")
            (source / "src").mkdir(parents=True)
            current = before.replace("one", "unrelated")
            (source / "src/one").write_text(current)
            (source / "src/two").write_text("original\n")
            changes = {rescue["sha"](x): (x, []) for x in (changed, conflict, direct, unsafe)}
            result = rescue["recover"](source, out, changes, original)
            win, blocked, plain, outside = result["trials"]
            self.assertEqual(win["state"], "recovered")
            self.assertEqual(blocked["state"], "conflict")
            self.assertEqual(blocked["conflicts"], ["src/one"])
            self.assertNotIn("patch", blocked)
            self.assertEqual(plain["state"], "direct")
            self.assertEqual(outside["state"], "unsupported")
            self.assertEqual(result["unique_outputs"], 2)
            self.assertEqual(git("ls-files", "--stage"), index)
            self.assertEqual((source / "src/one").read_text(), current)
            self.assertEqual((source / "src/two").read_text(), "original\n")
            subprocess.run(["git", "apply", "--no-index", out / win["patch"]], cwd=source, check=True)
            self.assertEqual((source / "src/one").read_text(), current.replace("four", "FOUR"))
            self.assertEqual((source / "src/two").read_text(), "original\n")

    def test_refuses_modified_archive_and_output_inside_snapshot(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "source"
            (src / "src").mkdir(parents=True)
            (src / "src/main").write_text("old")
            repo = rescue["trace"]["ROOT"]
            with self.assertRaisesRegex(ValueError, "outside"):
                rescue["recover"](src, src / "out", {}, repo)
            with self.assertRaisesRegex(ValueError, "Changed input"):
                rescue["recover"](src, root / "out", {"wrong": (b"new", [])}, repo)


if __name__ == "__main__":
    unittest.main()
