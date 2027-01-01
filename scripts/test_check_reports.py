"""Run with python3 -B scripts/test_check_reports.py."""

import json
import re
import runpy
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
reports = runpy.run_path(str(Path(__file__).with_name("check-reports.py")))
update = runpy.run_path(str(Path(__file__).with_name("update-reports.py")))
VERSION = "9.9.9"


class ReportTests(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        self.root = Path(self.folder.name)
        pictures = [f"docs/images/{path.name}" for path in (ROOT / "docs/images").glob("*.svg")]
        for name in (reports["README"], reports["PROGRESS"], reports["BUGS"], reports["DRAW"], reports["COUNT"], update["ARENA"], "docs/arena.md", "docs/nuget.md", "docs/github-action.md", *reports["PROJECTS"], *pictures):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, self.root / name)

    def wrong(self, release=False):
        return list(reports["check"](self.root, release))

    def change(self, name, before, after):
        path = self.root / name
        text = path.read_text(encoding="utf-8")
        self.assertIn(before, text)
        path.write_text(text.replace(before, after, 1), encoding="utf-8")

    def change_state(self, state, numbers=False):
        """Gives the first report another state, whatever it has today, and with `numbers` the sentences as well."""
        text = (self.root / reports["BUGS"]).read_text(encoding="utf-8")
        line = next(line for line in text.splitlines() if reports["states_of"](line))
        text = text.replace(line, f"{line.rstrip().rstrip('|').rstrip().rsplit(' | ', 1)[0]} | {state} |")
        (self.root / reports["BUGS"]).write_text(reports["with_numbers"](text, text) if numbers else text, encoding="utf-8")
        if numbers:
            readme = (self.root / reports["README"]).read_text(encoding="utf-8")
            (self.root / reports["README"]).write_text(reports["with_numbers"](readme, text), encoding="utf-8")

    def test_what_is_in_the_repository_agrees(self):
        self.assertEqual(self.wrong(), [])

    def test_a_report_that_changes_its_state_changes_the_numbers(self):
        self.change_state("open", numbers=True)
        self.assertEqual(self.wrong(), [])
        self.change_state("[released](https://example.org) today")
        self.assertEqual([w.split(":")[0] for w in self.wrong()], [reports["BUGS"], reports["README"]])

    def test_a_state_that_is_none_is_named(self):
        self.change_state("sleeping")
        self.assertIn(f"{reports['BUGS']}: 'sleeping' is no state of a report", self.wrong())

    def change_count(self, change):
        data = json.loads((self.root / reports["COUNT"]).read_text(encoding="utf-8"))
        change(data)
        (self.root / reports["COUNT"]).write_text(json.dumps(data), encoding="utf-8")

    def test_a_new_count_has_to_be_in_every_place(self):
        def one_more(data):
            row = next(row for row in data["libraries"].values() if row["refused"])
            row["model"], row["refused"] = row["model"] + 1, row["refused"] - 1
            data["reasons"][max(data["reasons"], key=data["reasons"].get)] -= 1
            for noted in data["by hand"]["sentences"]:
                if noted["models"] == data["history"][-1]["models"]:
                    noted["models"] += 1
            data["history"][-1]["models"] += 1

        self.change_count(one_more)
        self.assertEqual({w.split(":")[0] for w in self.wrong()},
                         {reports["PROGRESS"], reports["README"], "docs/images/progress-light.svg", "docs/images/progress-dark.svg"})

    def test_the_kernel_has_the_same_numbers_everywhere(self):
        def one_more(data):
            data["kernel"]["model"], data["kernel"]["refused"] = data["kernel"]["model"] + 1, data["kernel"]["refused"] - 1

        self.change_count(one_more)
        self.assertEqual({w.split(":")[0] for w in self.wrong()},
                         {reports["PROGRESS"], reports["README"], "docs/images/kernel-light.svg", "docs/images/kernel-dark.svg"})

    def test_a_number_of_the_count_cannot_be_changed_by_hand(self):
        text = (self.root / reports["PROGRESS"]).read_text(encoding="utf-8")
        reason = re.search(r"^\| Other reasons \| ([\d,]+) \|$", text, re.M)
        library = re.search(r"^\| [^|\n]+ \| [^|\n]+ \| [\d,]+ \| [\d,]+ \| ([\d,]+) \| \d+ % \|$", text, re.M)
        for m in (reason, library):
            (self.root / reports["PROGRESS"]).write_text(text[:m.start(1)] + "98,765" + text[m.end(1):], encoding="utf-8")
            self.assertEqual([w.split(":")[0] for w in self.wrong()], [reports["PROGRESS"]])

    def test_the_count_itself_has_to_fit_together(self):
        self.change_count(lambda data: data["reasons"].update(other=data["reasons"]["other"] + 1))
        self.assertTrue(any("the reasons add up to" in w for w in self.wrong()))

    def test_a_number_that_is_there_twice_is_seen(self):
        path = self.root / reports["COUNT"]
        text = path.read_text(encoding="utf-8")
        twice = re.sub(r'("kernel": \{\s*)("model": \d+)', r'\1"model": 1, \2', text)
        self.assertNotEqual(twice, text)
        path.write_text(twice, encoding="utf-8")
        self.assertEqual(self.wrong(), ["model is there twice in one place"])
        self.assertIn(f"{reports['COUNT']}: nobody can say whether it was counted from what is here: model is there twice in one place", self.wrong(release=True))

    def test_a_release_needs_reports_of_its_own(self):
        update["write"](self.root, list(update["version_pages"](self.root, VERSION)))
        self.assertEqual(self.wrong(), [])
        wrong = self.wrong(release=True)
        for name, word in ((reports["PROGRESS"], "counted"), (reports["BUGS"], "looked"), (reports["DRAW"], "picture")):
            self.assertTrue(any(w.startswith(name) and word in w and VERSION in w for w in wrong), (name, wrong))

    def git(self, *command):
        subprocess.run(["git", "-C", str(self.root), "-c", "user.name=a", "-c", "user.email=a@example.org", "-c", "commit.gpgsign=false", *command], check=True, capture_output=True)

    def test_a_release_has_the_sources_that_were_counted(self):
        count = runpy.run_path(str(ROOT / reports["COUNTS"]))
        said = lambda: [w for w in self.wrong(release=True) if w.startswith(reports["COUNT"])]
        self.assertIn("nobody can say", said()[0])
        for name in (*count["INPUTS"], "scripts/check-lean-profiles.sh"):
            path = self.root / name
            if (ROOT / name).is_dir():
                path = path / "Code.cs"
            path.parent.mkdir(parents=True, exist_ok=True)
            if not path.exists():
                shutil.copy(ROOT / name, path) if (ROOT / name).is_file() else path.write_text("code", encoding="utf-8")
        self.git("init", "-q")
        for content in ("code", "a repair"):
            (self.root / "src/Code.cs").write_text(content, encoding="utf-8")
            self.git("add", "-A")
            self.git("commit", "-q", "-m", content)
            if content == "code":
                self.change_count(lambda data: data.update({"counted from": count["counted_from"](self.root)}))
                self.assertEqual(said(), [])
        self.assertEqual(said(), [f"{reports['COUNT']}: src is another than the one that was counted. The workflow publish-count.yml counts again"])
        # Between two releases the sources go on, and the numbers are those of the last one.
        self.assertEqual([w for w in self.wrong() if w.startswith(reports["COUNT"])], [])

    def test_a_figure_of_the_arena_cannot_be_changed_by_hand(self):
        figures = json.loads((self.root / update["ARENA"]).read_text(encoding="utf-8"))
        place = f"placed {update['ordinal'](figures['place'])} of"
        for name in ("README.md", "docs/arena.md", "docs/nuget.md"):
            self.change(name, place, "placed 99th of")
        self.assertEqual([w.split(":")[0] for w in self.wrong()], ["README.md", "docs/arena.md", "docs/nuget.md"])

    def test_the_picture_of_the_times_has_the_figures_of_the_arena(self):
        figures = json.loads((self.root / update["ARENA"]).read_text(encoding="utf-8"))
        figures["workloads"]["Mathlib"]["wall"] += 10
        (self.root / update["ARENA"]).write_text(json.dumps(figures), encoding="utf-8")
        self.assertEqual({w.split(":")[0] for w in self.wrong()}, {"README.md", "docs/arena.md", "docs/nuget.md", "docs/images/mathlib-light.svg", "docs/images/mathlib-dark.svg"})

    def test_every_example_names_the_version_of_the_packages(self):
        for name in ("README.md", "docs/github-action.md"):
            path = self.root / name
            path.write_text(re.sub(r"(Diesis@v\d+\.\d+\.\d+)", r"\1-rc1", path.read_text(encoding="utf-8"), count=1), encoding="utf-8")
        self.assertEqual([w.split(":")[0] for w in self.wrong()], ["README.md", "docs/github-action.md"])

    def test_a_proposed_repair_changes_the_sentence(self):
        self.change_state("open", numbers=True)
        self.change_state("open. A [repair](https://example.org) is proposed")
        self.assertEqual(len(self.wrong()), 1)
        self.change_state("open. A [repair](https://example.org) is proposed", numbers=True)
        self.assertEqual(self.wrong(), [])

    def test_a_share_has_to_fit_its_count(self):
        share = f"{100 * runpy.run_path(str(self.root / reports['DRAW']))['MODELS'][-1][2] / runpy.run_path(str(self.root / reports['DRAW']))['METHODS']:.0f} %.\""
        self.change(reports["README"], share, "99 %.\"")
        wrong = self.wrong()
        self.assertEqual({w.split(":")[0] for w in wrong}, {reports["README"]})
        self.assertTrue(any("the words for the picture" in w for w in wrong), wrong)

    def test_the_packages_have_one_version(self):
        text = (self.root / reports["PROJECTS"][0]).read_text(encoding="utf-8")
        (self.root / reports["PROJECTS"][0]).write_text(text.replace("<Version>", "<Version>9", 1), encoding="utf-8")
        self.assertTrue(any("different versions" in w for w in self.wrong()))


if __name__ == "__main__":
    unittest.main()
