"""Run with python3 -B scripts/test_submission_progress.py."""

from pathlib import Path
import runpy
import unittest

tracker = runpy.run_path(str(Path(__file__).with_name("submission-progress.py")))
compare = tracker["comparisons"]
BASE = dict(campaign="a", cpus="0-7", input="mathlib", sha256="a" * 64, method="native", jobs="8", run="1",
            revision=tracker["SUBMISSION"], kernel="default", checked="714712", assumed="4",
            failed="0", budget="0", verdict="accepted", fuel="300", cpu_s="120", wall_s="30",
            reader_s="5", peak_kib="100", guest_instructions="", retired_instructions="")
TRIAL = dict(BASE, revision="b" * 40, kernel="v3", cpu_s="60")


class TrackerTests(unittest.TestCase):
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
