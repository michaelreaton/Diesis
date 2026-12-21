"""Run with python3 -B scripts/test_trace_kernel.py."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

trace = runpy.run_path(str(Path(__file__).with_name("trace-kernel.py")))
PASS = """Checked    4   definitions
Assumed    1   axiom
Failed     0
Budget     0
  WORK: fuel burned 1,006, universe level steps 10
VERDICT   accepted: every declaration was checked
TRACE total 12 2 1 4 1
TRACE value EvalNeutral/NeuApp 8
TRACE value Eval/NeuConst 4
TRACE edge InferAppSpecialized>EvalNeutral 23 8 19 10
TRACE edge Eval>Eval 7 4 0 2
TRACE shape 20/3/RXE= 8 7 2 1 5 17 14 8 5 3
"""


def sample(raw=PASS):
    return dict(trace["parse"](raw), source="abc", revision="worktree",
                lean="4.38.0-rc1", input="sample", instrument="script")


class TraceTests(unittest.TestCase):
    def test_disjoint_counts_and_overlapping_roles(self):
        data = sample()
        self.assertEqual(data["created"], 12)
        self.assertEqual(data["fuel"], 1006)
        self.assertEqual(data["uses"]["both"], 1)
        self.assertEqual(data["shape"]["Eq/3 #20"]["expanded"], 14)
        self.assertEqual(data["edge"]["Eval>Eval"]["created"], 4)

    def test_reports_lost_and_new_paths_even_when_the_total_is_flat(self):
        before = sample()
        after = sample(PASS.replace("EvalNeutral", "EvalRev"))
        output = StringIO()
        with redirect_stdout(output):
            trace["report"](after, before, 2)
        self.assertIn("-8  EvalNeutral/NeuApp", output.getvalue())
        self.assertIn("+8  EvalRev/NeuApp", output.getvalue())

    def test_incomplete_or_refused_runs_do_not_score(self):
        for old, new in [
                ("accepted", "rejected"), ("Budget     0", "Budget     1"),
                ("Failed     0", "Failed     1"), ("total 12", "total 11"),
                ("2 1 4 1", "2 1 4 2"), ("NeuApp 8", "NeuApp 7"),
                ("23 8 19", "23 7 19"), ("8 7 2 1 5", "8 7 2 1 4"),
                ("TRACE shape", "missing"), ("TRACE edge Eval", "missing")]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                sample(PASS.replace(old, new))

    def test_different_source_and_fuel_allowed_only_on_matching_input_and_counts(self):
        after = sample()
        after.update(source="other", fuel=1010)
        trace["compare"](sample(), after)
        for key in ("lean", "input", "instrument", "counts"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                trace["compare"](sample(), dict(after, **{key: "changed"}))

    def test_missing_or_ambiguous_trace_point_fails_closed(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "checker.cs"
            for source in ("", "hook hook"):
                path.write_text(source)
                with self.assertRaises(ValueError):
                    trace["inject"](path, "hook", "insert")
                self.assertEqual(path.read_text(), source)

    def test_incremental_directory_reuses_only_unchanged_project_layout(self):
        sync = trace["sync_sources"]
        with tempfile.TemporaryDirectory() as folder:
            staged = Path(folder) / "source"
            session = Path(folder) / "cache"
            staged.mkdir()
            (staged / "a.cs").write_text("old")
            (staged / "b.cs").write_text("fixed")
            first = sync(staged, session)
            stamp = (first / "b.cs").stat().st_mtime_ns
            (staged / "a.cs").write_text("new")
            self.assertEqual(sync(staged, session), first)
            self.assertEqual((first / "a.cs").read_text(), "new")
            self.assertEqual((first / "b.cs").stat().st_mtime_ns, stamp)
            (staged / "a.cs").unlink()
            second = sync(staged, session)
            self.assertNotEqual(first, second)
            self.assertFalse((second / "a.cs").exists())
            (staged / "a.csproj").write_text("one")
            third = sync(staged, session)
            (staged / "a.csproj").write_text("two")
            self.assertNotEqual(sync(staged, session), third)

    def test_build_failure_does_not_run_the_previous_binary(self):
        check = trace["build_trace"]
        with tempfile.TemporaryDirectory() as folder, patch("subprocess.run") as command, patch.dict(
                check.__globals__, instrument=lambda _: None):
            command.return_value.returncode = 1
            command.return_value.stdout = "failed compile"
            with self.assertRaisesRegex(ValueError, "failed compile"):
                check(Path(folder), "4.36.0")
            command.assert_called_once()

    def test_only_supported_experiments_can_be_swept(self):
        choices = trace["settings"]
        self.assertEqual(choices("RUN_TERMS=0,32"), [{"RUN_TERMS": 0}, {"RUN_TERMS": 32}])
        for bad in ("NOPE=1", "PROOF_ARGUMENTS=2", "RUN_TERMS=-1", "DIRECT_UNFOLD="):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                choices(bad)

    def test_frozen_trial_skips_compiler_and_checks_provenance(self):
        import argparse
        import hashlib
        import json
        run = trace["run"]
        with tempfile.TemporaryDirectory() as folder:
            session = Path(folder)
            frozen = session / "frozen"
            frozen.mkdir()
            dll = frozen / "diesis.dll"
            dll.write_bytes(b"old")
            (session / "sample.ndjson").write_bytes(b"input")
            data = sample()
            data.update(root=str(trace["ROOT"]), binary=trace["fingerprint"](frozen),
                        input=hashlib.sha256(b"input").hexdigest(),
                        instrument=hashlib.sha256(trace["TRACE"].read_bytes() +
                            Path(trace["__file__"]).read_bytes()).hexdigest())
            (session / "control.json").write_text(json.dumps(data))
            args = argparse.Namespace(export=None, baseline=None, prefix=None, build=False,
                                      top=1, save=None, label="test")
            with patch.dict(run.__globals__, build_trace=None, snapshot=None), patch("subprocess.run") as command:
                command.return_value.returncode = 0
                command.return_value.stdout = PASS
                with redirect_stdout(StringIO()):
                    run(args, session, {"RUN_TERMS": 32})
                command.assert_called_once()
                self.assertEqual(command.call_args.args[0][:2], ["dotnet", "diesis.dll"])
                self.assertEqual(command.call_args.kwargs["env"]["DIESIS_RUN_TERMS"], "32")
                dll.write_bytes(b"changed")
                with self.assertRaisesRegex(ValueError, "binary changed"):
                    run(args, session)
                command.assert_called_once()


if __name__ == "__main__":
    unittest.main()
