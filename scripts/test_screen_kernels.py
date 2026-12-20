"""Run with python3 -B scripts/test_screen_kernels.py on Linux."""

from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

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
    def test_build_selects_the_same_kernel_for_driver_and_trial(self):
        build = screen["build"]
        for kernel in ("v3", "v4", "v5"):
            commands = []
            with (self.subTest(kernel=kernel), patch("shutil.copyfile"),
                  patch.dict(build.__globals__, run_logged=lambda args, log: commands.append(args))):
                for init in (True, False):
                    build(Path("work"), Path("log"), init, kernel)
                self.assertEqual(len(commands), 2)
                for command in commands:
                    self.assertIn(f"-p:Diesis{kernel.upper()}=true", command)
        with self.assertRaisesRegex(ValueError, "Unknown kernel"):
            build(Path("work"), Path("log"), False, "unknown")

    def test_pin_both_arms_to_an_allowed_cpu(self):
        allowed = os.sched_getaffinity(0)
        cpu = max(allowed)
        self.assertEqual(screen["lanes"](cpu), (cpu, cpu))
        self.assertEqual(os.sched_getaffinity(0), allowed)
        with self.assertRaisesRegex(ValueError, "allowed"):
            screen["lanes"](cpu + 1)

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

    def test_warn_on_reversed_cpu_and_wall_order(self):
        report = screen["report"]
        # Replay the control/trial pattern seen with byte-identical kernels.
        left = report(TIMED.replace("42.100 50.200", "51 100"), 0)
        right = report(TIMED.replace("42.100 50.200", "59 59"), 0)
        for a, b in [(left, right), (right, left)]:
            with redirect_stdout(StringIO()) as out:
                screen["compare"](a, b, warm=False)
            self.assertIn("CPU and elapsed time disagree", out.getvalue())
            self.assertIn("51.0%", out.getvalue())
            self.assertIn("100.0%", out.getvalue())
        with redirect_stdout(StringIO()) as out:
            screen["compare"](report(TIMED, 0), right, warm=False)
        self.assertNotIn("disagree", out.getvalue())


if __name__ == "__main__":
    unittest.main()
