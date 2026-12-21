"""Run with python3 -B scripts/test_submission_progress.py."""

from pathlib import Path
import runpy
import unittest

tracker = runpy.run_path(str(Path(__file__).with_name("submission-progress.py")))
compare = tracker["comparisons"]
BASE = dict(campaign="a", cpus="0-7", input="mathlib", sha256="a" * 64, method="native", jobs="8", run="1",
            revision=tracker["RELEASE"][0], kernel=tracker["RELEASE"][1], checked="714712", assumed="4",
            failed="0", budget="0", verdict="accepted", fuel="300", cpu_s="120", wall_s="30",
            reader_s="5", peak_kib="100", guest_instructions="", retired_instructions="")
TRIAL = dict(BASE, revision="b" * 40, kernel="v3", cpu_s="60")


class TrackerTests(unittest.TestCase):
    def test_release_is_required_unless_historical_is_requested(self):
        revision, kernel = tracker["HISTORICAL"]
        old = dict(BASE, revision=revision, kernel=kernel)
        for wrong in (old, dict(BASE, kernel="v5"), dict(BASE, revision=revision)):
            with self.assertRaises(ValueError):
                list(compare([wrong, TRIAL]))
        self.assertEqual(next(compare([old, TRIAL], tracker["HISTORICAL"]))[-2], -50)
        self.assertEqual(next(compare([BASE, TRIAL, old]))[-2], -50)

    def test_bundled_release_series_and_legacy_campaigns(self):
        import csv
        self.assertEqual(tracker["RELEASE"][1], "nuget-1.2.0")
        for name, key in [("arena-progress.csv", "RELEASE"), ("release-progress.csv", "PREVIOUS"),
                          ("submission-progress.csv", "HISTORICAL")]:
            with (tracker["DOCS"] / name).open() as stream:
                rows = list(compare(csv.DictReader(stream), tracker[key]))
                self.assertTrue(rows)
            if key == "RELEASE":
                mathlib = next(r for r in rows if r[1] == "mathlib" and r[7] == "retired_instructions")
                self.assertEqual(mathlib[8:10], (324_008_579_481, 509_053_013_031))

    def test_summary_never_merges_two_builds_with_the_same_short_revision(self):
        other = dict(TRIAL, revision="b" * 8 + "c" * 32, cpu_s="90")
        _, first, second = tracker["summary"](compare([BASE, TRIAL, other]))
        self.assertNotEqual(first[1], second[1])
        self.assertEqual((first[3], second[3]), ("-50.00%", "-25.00%"))

    def test_summary_keeps_campaigns_and_instruction_methods_separate(self):
        rows = [BASE, TRIAL, dict(BASE, campaign="b", cpu_s="80"), dict(TRIAL, campaign="b")]
        for build, count in [(BASE, 2000), (TRIAL, 1800)]:
            rows.append({**build, **dict.fromkeys(tracker["NATIVE"], ""),
                         "method": "guest_instructions", "guest_instructions": count})
        header, first, second = tracker["summary"](compare(rows))
        self.assertEqual(header[-1], "mathlib guest_instructions (8w)")
        self.assertEqual(first[3:], ("-50.00%", "+0.00%", "+0.00%", "+0.00%", "-10.00%"))
        self.assertEqual(second[3:], ("-25.00%", "+0.00%", "+0.00%", "+0.00%", "—"))

    def test_ratio_of_means_and_multiple_builds(self):
        rows = [BASE, TRIAL, dict(BASE, run="2", cpu_s="80"), dict(TRIAL, run="2", cpu_s="90")]
        rows += [dict(row, kernel="default", cpu_s="105") for row in rows if row["kernel"] == "v3"]
        result = [r for r in compare(rows) if r[7] == "cpu_s"]
        self.assertEqual(result[0][-4:], (100, 75, -25, 100 / 75))
        self.assertAlmostEqual(result[1][-2], 5)

    def test_instruction_measures_have_independent_baselines(self):
        rows = []
        for method in tracker["COUNTERS"]:
            for build, count in [(BASE, 1000), (TRIAL, 850)]:
                rows.append({**build, **dict.fromkeys(tracker["NATIVE"], ""), "method": method, method: count})
        self.assertEqual(len(list(compare(rows))), 4)
        with self.assertRaises(ValueError):
            list(compare(rows[1:]))

    def test_unmatched_or_invalid_rows(self):
        for field, value in (("run", "2"), ("jobs", "1"), ("campaign", "b"), ("sha256", "c" * 64),
                             ("checked", "1"), ("assumed", "0"), ("failed", "1"), ("budget", "1"),
                             ("verdict", "rejected"), ("cpu_s", "nan"), ("cpu_s", "0"),
                             ("guest_instructions", "1"), ("revision", "abcd"), ("cpus", ""), ("fuel", "1.2")):
            with self.subTest(field=field), self.assertRaises(ValueError):
                list(compare([BASE, dict(TRIAL, **{field: value})]))
        for rows in [[], [TRIAL], [BASE], [BASE, TRIAL, TRIAL], [dict(BASE, kernel="v3"), TRIAL]]:
            with self.assertRaises(ValueError):
                list(compare(rows))


if __name__ == "__main__":
    unittest.main()
