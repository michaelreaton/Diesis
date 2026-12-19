"""Run with python3 -B scripts/test_screen_kernels.py on Linux."""

from pathlib import Path
import runpy
import tempfile
import unittest

screen = runpy.run_path(str(Path(__file__).with_name("screen-kernels.py")))
PASS = """Checked    10,000   definitions
Assumed         3   axioms
Failed          0
Budget          0   declined
  WORK: fuel burned 123,456, universe level steps 10
VERDICT   accepted: every declaration was checked
"""
TIMED = PASS + "SCREEN 42.100 50.200 1234\n"


class ScreenTests(unittest.TestCase):
    def test_prefix_stops_after_complete_declaration(self):
        with tempfile.TemporaryDirectory() as name:
            source, target = Path(name) / "source", Path(name) / "prefix"
            first = b'{"meta":{}}\n{"ie":1,"const":{}}\n{"axiom":{}}\n{"thm":{}}\n'
            source.write_bytes(first + b'{"quot":{}}\n')
            screen["prefix"](source, target, 2)
            self.assertEqual(target.read_bytes(), first)
            with self.assertRaises(ValueError):
                screen["prefix"](source, target.with_suffix(".short"), 4)

    def test_cold_and_warm_samples(self):
        report = screen["report"]
        counts, fuel, samples = report(TIMED, 0)
        self.assertEqual(counts, [10000, 3, 0, 0])
        self.assertEqual(fuel, 123456)
        self.assertEqual(samples, [[42.1, 50.2, 1234]])
        self.assertEqual(report(PASS + TIMED * 2, 2), (counts, fuel, samples * 2))

    def test_every_pass_must_agree(self):
        for old, new in [("accepted", "rejected"), ("Failed          0", "Failed          1"),
                         ("Budget          0", "Budget          1"), ("SCREEN", "missing"),
                         ("10,000", "9,999"), ("123,456", "12")]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                screen["report"](PASS + TIMED.replace(old, new), 1)

    def test_decline_or_different_counts_cannot_look_faster(self):
        report = screen["report"]
        with self.assertRaises(ValueError):
            report(TIMED.replace("Budget          0", "Budget          1"), 0)
        with self.assertRaises(ValueError):
            screen["compare"](report(TIMED, 0), report(TIMED.replace("10,000", "9,999"), 0), warm=False)


if __name__ == "__main__":
    unittest.main()
