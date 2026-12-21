"""Contracts for the cold CLI cross-check of a verified warm batch."""

import contextlib
import io
import json
from pathlib import Path
import runpy
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch

tool = runpy.run_path(str(Path(__file__).with_name("cold-replay.py")))
serial = """Checked   2,500
Assumed   4
Failed    0
Budget    0
  WORK: fuel burned 1,234, universe level steps 1
VERDICT   accepted: every declaration was checked
"""
parallel = "  checking on 8 threads; a file that is not accepted is checked again on one\n" + serial
counts = [2500, 4, 0, 0]


class ColdReplayTests(unittest.TestCase):
    def test_reject_serial_fallback_and_wrong_workers(self):
        self.assertEqual(tool["check"](parallel, counts, 8), 1234)
        self.assertEqual(tool["check"](serial, counts, 1), 1234)
        for report, workers in [(parallel, 1), (serial, 8), (parallel.replace("8 threads", "2 threads"), 8),
                                (parallel + "Checking again on one thread.", 8)]:
            with self.assertRaisesRegex(ValueError, "fallback"):
                tool["check"](report, counts, workers)

    def test_bad_verdict_or_mismatched_counts(self):
        for report in (serial.replace("accepted", "declined"), serial + serial, serial.replace("2,500", "2"),
                       serial + "VERDICT   rejected: invalid term\n",
                       serial.replace("Budget    0", "Budget    1"), serial.replace("1,234", "none")):
            with self.assertRaises(ValueError):
                tool["check"](report, counts, 1)

    def test_balanced_order_and_median(self):
        ids = ["001", "003"]
        self.assertEqual(list(tool["schedule"](ids, 2)), [(0, "001"), (0, "003"), (1, "003"), (1, "001")])
        for selection, passes in [(["001"], 2), (ids, 0), (ids * 2, 1)]:
            with self.assertRaises(ValueError):
                list(tool["schedule"](selection, passes))
        rows = [dict(id=k, warm_guest=w, cold_guest=n) for k, w, n in
                [("001", 20, 95), ("003", 18, 112), ("003", 18, 108), ("001", 20, 105)]]
        ref, candidate = tool["compare"](rows, ids)
        self.assertFalse(ref["reversal"])
        self.assertTrue(candidate["reversal"])
        self.assertEqual(candidate["evidence"], "separate ranges")
        self.assertEqual(tool["compare"](rows[:2], ids)[1]["evidence"], "single pass")
        rows[2]["cold_guest"] = 105
        overlap = tool["compare"](rows, ids)[1]
        self.assertTrue(overlap["reversal"])
        self.assertEqual(overlap["evidence"], "overlapping ranges")
        self.assertAlmostEqual(candidate["cold_saved_pct"], -10)
        self.assertAlmostEqual(candidate["warm_saved_pct"], 10)

    def test_restore_and_run_cli_with_tiering_and_no_measure_probe(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            args = SimpleNamespace(output=root / "output", session=root / "session", batch=root / "batch",
                                   workers=8, repeats=1, native_only=False, ids=["001", "002"], valgrind="vg")
            base = dict(counts=counts, input="sample", lean="version")
            picks = [dict(id=k, runner="r", fuel=1234, settings={}, source="s", instructions=100) for k in args.ids]
            snap = dict(rows=picks, failed={}, version="vg1")

            def restore(saved, binary, row):
                (binary / "Meter.runtimeconfig.json").write_text("runtime")
                (binary / "diesis.dll").touch()

            def process(cmd, cwd, env, stdout, stderr, check):
                self.assertEqual(cmd[-5].name, "diesis.dll")
                self.assertEqual(cmd[-4:], ["--arena-export", args.session / "sample.ndjson", "--jobs", "8"])
                self.assertEqual(cmd[-5].with_name("diesis.runtimeconfig.json").read_text(), "runtime")
                self.assertNotIn("DOTNET_TieredCompilation", env)
                self.assertEqual(env["DOTNET_PROCESSOR_COUNT"], "8")
                self.assertNotIn("--instr-at-start=no", cmd)
                stdout.write(parallel)
                stderr.write("I refs: 1,050\n")
                (cwd / "count").write_text("summary: 1050\n")

            with (patch.dict(tool["os"].environ, {}, clear=True),
                  patch.dict(tool["meter"]["batch"], control=lambda p: base),
                  patch.dict(tool["status"], snapshot=lambda *a: snap),
                  patch.dict(tool["meter"], restore=restore),
                  patch("shutil.which", return_value="/vg"),
                  patch("subprocess.check_output", side_effect=["vg1", "runtime"]),
                  patch("subprocess.run", side_effect=process),
                  contextlib.redirect_stdout(io.StringIO())):
                tool["run"](args)
            rows = json.loads((args.output / "comparison.json").read_text())
            self.assertEqual([row["cold_median"] for row in rows], [1050, 1050])
            self.assertEqual(len((args.output / "results.jsonl").read_text().splitlines()), 2)


if __name__ == "__main__":
    unittest.main()
