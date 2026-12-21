"""Run with python3 -B scripts/test_measure_batch.py."""

from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest

meter = runpy.run_path(str(Path(__file__).with_name("measure-batch.py")))
selection = runpy.run_path(str(Path(__file__).with_name("select-runners.py")))
live = runpy.run_path(str(Path(__file__).with_name("batch-status.py")))
PASS = """Checked    1,234   definitions
Assumed    1   axioms
Failed     0
Budget     0
  WORK: fuel burned 1,006, universe level steps 10
VERDICT   accepted: every declaration was checked
"""


class MeterTests(unittest.TestCase):
    def test_both_published_scores_are_reproduced_on_each_prefix(self):
        samples = [
            ("3ecc466b27e2b18099b0aa843a0f99409475f4a71c8d1bf184c413adfd4e67a2",
             9_204_421_800, 5_017_538_283),
            ("133fc2c8aaf7f201b59a81a637eb634a6b897b5888011ea0de7dcf9fff83842f",
             48_557_201_527, 27_115_936_629),
        ]
        for digest, old, new in samples:
            def project(count):
                return meter["standings"](dict(input=digest, lean="4.38.0-rc1"), "valgrind-3.26.0", count)

            with self.subTest(digest=digest):
                self.assertEqual(project(old)["estimated_mathlib"], 509_053_013_031)
                self.assertEqual(project(old)["rank_dec21"], 8)
                result = project(new)
                self.assertEqual(result["estimated_mathlib"], 324_008_579_481)
                self.assertEqual(result["rank_dec21"], 3)
                self.assertEqual(result["release_sample"], new)
                self.assertEqual(result["release_mathlib"], 324_008_579_481)
                self.assertEqual(result["saved_vs_120_pct"], 0)
                self.assertEqual(result["estimated_saved_vs_120_pct"], 0)
                self.assertIn("+0.000% on prefix vs 1.2.0", meter["comparison"](result))
                self.assertGreater(project(new - 1)["estimated_saved_vs_120_pct"], 0)
                self.assertAlmostEqual(result["estimated_saved_vs_110_pct"], 36.35072, places=5)
                self.assertAlmostEqual(result["cut_to_first_pct"], 22.90566, places=5)
                self.assertAlmostEqual(result["saved_vs_110_pct"], 100 * (1 - new / old))
                self.assertFalse(result["extrapolated"])
                self.assertIn("extrapolated", meter["comparison"](project(new - 1)))
                self.assertTrue(project(new - 1)["extrapolated"])
                threshold = result["first_max_sample"]
                self.assertEqual(project(threshold)["rank_combined"], 1)
                self.assertEqual(project(threshold + 1)["rank_combined"], 2)
                self.assertTrue(project(old + 1)["extrapolated"])
                self.assertLess(project(new - 1)["estimated_mathlib"], result["estimated_mathlib"])

    def test_snapshot_ranks_and_exact_instruction_targets(self):
        sample = dict(input="133fc2c8aaf7f201b59a81a637eb634a6b897b5888011ea0de7dcf9fff83842f",
                      lean="4.38.0-rc1")

        def project(n):
            return meter["standings"](sample, "valgrind-3.26.0", n)

        release = project(48_557_201_527)
        self.assertEqual((release["rank_current"], release["rank_combined"]), (5, 10))
        candidate = project(30_496_249_362)
        self.assertEqual((candidate["rank_current"], candidate["rank_combined"]), (3, 7))
        self.assertEqual(candidate["next_combined"], "nano-lean")
        self.assertEqual(candidate["next_max_sample"], 27_878_866_344)
        self.assertEqual(project(candidate["next_max_sample"])["rank_combined"], 6)
        self.assertEqual(project(candidate["next_max_sample"] + 1)["rank_combined"], 7)
        first = candidate["first_max_sample"]
        self.assertEqual(first, 18_516_425_464)
        self.assertEqual(project(first + 1)["rank_current"], 2)
        self.assertEqual(project(first)["rank_combined"], 1)
        self.assertIsNone(project(first)["next_combined"])
        self.assertIsNone(project(first)["next_max_sample"])

    def test_projection_needs_matched_sample_and_uses_candidate_as_gap_denominator(self):
        project = meter["standings"]
        version = "valgrind-3.26.0"
        sample = dict(input="133fc2c8aaf7f201b59a81a637eb634a6b897b5888011ea0de7dcf9fff83842f",
                      lean="4.38.0-rc1")
        result = project(sample, version, 32_000_923_747)
        self.assertEqual(result["estimated_mathlib"], 366_167_457_628)
        self.assertAlmostEqual(result["saved_vs_110_pct"], 34.09644, places=5)
        self.assertAlmostEqual(result["cut_to_first_pct"], 31.78196, places=5)
        self.assertEqual(project(sample, version, 48_557_201_527)["saved_vs_110_pct"], 0)
        self.assertGreater(project(sample, version, 20_000_000_000)["cut_to_first_pct"], 0)
        self.assertEqual(project(sample, version, 18_000_000_000)["cut_to_first_pct"], 0)
        self.assertIsNone(project(sample, "other", 1))
        self.assertIsNone(project(dict(sample, input="other"), version, 1))
        self.assertIsNone(project(dict(sample, lean="4.36.0"), version, 1))
        with self.assertRaises(ValueError):
            project(sample, version, 0)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_select_runners_relabels_colliding_slots_and_checks_raw_evidence(self):
        control = dict(input="input", binary="binary", instrument="hooks", source="base", lean="4.38")
        base = dict(control, settings={}, counts=[1234, 1, 0, 0], fuel=1006)
        trials = []
        for key in ("161", "162"):
            archive = self.root / key
            trials.append((key, archive, "002"))
            rows = []
            for slot in ("control", "002"):
                folder = archive / slot
                folder.mkdir(parents=True)
                for name in ("Meter.dll", "Meter.deps.json", "Meter.runtimeconfig.json", "libmeterprobe.so"):
                    (folder / name).write_text(key)
                (folder / "stdout").write_text(PASS + "\nMEASURE\n" + PASS)
                (folder / "stderr").write_text("I refs: 123")
                (folder / "count").write_text("summary: 123\n")
                rows.append(dict(id=slot, label=slot, settings={}, source="base" if slot == "control" else key,
                                 binary="build", runner=meter["runner_hash"](folder), probe=meter["probe_hash"](folder),
                                 fuel=1006, instructions=123))
            summary = dict(version="test", control=control, results=rows)
            (archive / "summary.json").write_text(json.dumps(summary))
        out = self.root / "selected"
        selection["collect"](base, trials, out)
        saved = meter["replay_rows"](json.loads((out / "summary.json").read_text()), base, "test")
        self.assertEqual(list(saved), ["control", "161", "162"])
        self.assertEqual((out / "control/Meter.dll").read_text(), "161")
        self.assertEqual((out / "162/Meter.dll").read_text(), "162")
        self.assertEqual(saved["162"]["selected_from"], str(archive.resolve() / "002"))
        (archive / "002/Meter.dll").write_text("changed")
        with self.assertRaisesRegex(ValueError, "digest"):
            selection["collect"](base, trials, self.root / "broken")
        self.assertFalse((self.root / "broken/summary.json").exists())
        for bad in [trials * 2, [("../1", archive, "002")], [("3", archive, "999")]]:
            with self.assertRaises(ValueError):
                selection["select"](base, bad)
        for field, value in [("version", "other"), ("control", dict(control, input="other"))]:
            (archive / "summary.json").write_text(json.dumps(dict(summary, **{field: value})))
            with self.assertRaises(ValueError):
                selection["select"](base, trials)

    def test_pool_checks_every_control_and_keeps_first_hit_even_if_slower(self):
        base = dict(input="one", binary="frozen", source="root", instrument="hooks", lean="4.38")
        control = dict(source="root", settings={}, id="control")
        a, b = self.root / "a", self.root / "b"
        for d in (a, b):
            d.mkdir()
            rows = [control, dict(control, id="001", source="same", instructions=99 if d == a else 80)]
            if d == b:
                rows.append(dict(control, id="002", source="new"))
            summary = dict(control=base, results=rows, version="v")
            (d / "summary.json").write_text(json.dumps(summary))
        pool = meter["pool_measurements"]([a, b], base, "v")
        self.assertEqual(pool["same", ()][0], a / "001")
        self.assertEqual(pool["same", ()][1]["instructions"], 99)
        self.assertEqual(pool["new", ()][0], b / "002")
        summary["control"] = dict(base, input="changed")
        (b / "summary.json").write_text(json.dumps(summary))
        with self.assertRaisesRegex(ValueError, "input"):
            meter["pool_measurements"]([a, b], base, "v")

    def test_cache_only_reports_measurement_miss_before_any_build_or_run(self):
        fixture = runpy.run_path(str(Path(__file__).with_name("test_trace_kernel.py")))
        base = fixture["sample"]()
        trial = self.root / "001"
        trial.mkdir()
        (trial / "trace.json").write_text(json.dumps(dict(base, settings={"RUN_TERMS": 128})))
        args = SimpleNamespace(output=self.root / "out", batch=self.root, cache_only=True)
        args.output.mkdir()
        row = meter["measure"](dict(id="001"), args, base, None, None, None, cache={"unused": True})
        self.assertIn("No saved measurement for ('abc', (('RUN_TERMS', 128),))", row["error"])
        self.assertNotIn("instructions", row)

    def test_warmup_and_measured_pass_must_each_match_trace(self):
        check = meter["check_report"]
        expected = dict(fuel=1006, counts=[1234, 1, 0, 0])
        check(PASS + "MEASURE\n" + PASS, expected)
        for bad in [PASS.replace("accepted", "rejected"), PASS.replace("1,234", "1,235"),
                    PASS.replace("1,006", "1,007"), PASS.replace("Budget     0", "Budget 1"),
                    PASS + PASS, ""]:
            for first, second in [(PASS, bad), (bad, PASS)]:
                with self.assertRaises(ValueError):
                    check(first + "MEASURE\n" + second, expected)
        with self.assertRaises(ValueError):
            check(PASS + PASS, expected)

    def test_replay_accepts_new_input_but_must_match_profile_and_source(self):
        base = dict(input="first", lean="4.38", instrument="hooks", source="base")
        summary = dict(control=base, version="v", results=[dict(id="control", settings={}, source="base")])
        check = meter["replay_rows"]
        self.assertIn("control", check(summary, dict(base, input="second"), "v"))
        for key in ("source", "instrument", "lean"):
            with self.assertRaisesRegex(ValueError, key):
                check(summary, dict(base, **{key: "other"}), "v")
        with self.assertRaises(ValueError):
            check(summary, base, "old")
        with self.assertRaises(ValueError):
            check(dict(summary, results=summary["results"] * 2), base, "v")

    def test_replay_checks_both_passes_when_trial_fuel_is_unknown(self):
        check = meter["check_report"]
        self.assertEqual(check(PASS + "MEASURE\n" + PASS, dict(counts=[1234, 1, 0, 0])), 1006)
        for bad in ("1,006", "1,234"):
            with self.assertRaises(ValueError):
                check(PASS + "MEASURE\n" + PASS.replace(bad, "1"), dict(counts=[1234, 1, 0, 0]))

    def test_reuse_needs_the_exact_sample_and_unambiguous_trial_identities(self):
        base = dict(input="one", binary="frozen", source="root", instrument="hooks", lean="4.38")
        first = dict(source="root", settings={}, id="control")
        second = dict(source="root", settings={"RUN_TERMS": 512}, id="003")
        report = dict(control=base, results=[first, second], version="vg")
        index = meter["reuse_index"]
        cache = index(report, base, "vg")
        self.assertEqual(cache[meter["identity"](dict(second, id="007"))], second)
        for key in ("input", "binary", "source", "lean", "instrument"):
            with self.assertRaisesRegex(ValueError, key):
                index(report, dict(base, **{key: "changed"}), "vg")
        for extra in (dict(second, id="004"), dict(second, id="../003")):
            with self.assertRaises(ValueError):
                index(dict(report, results=[first, second, extra]), base, "vg")

    def test_reused_counts_keep_provenance_and_check_fuel_and_verdicts(self):
        prior, out = self.root / "old", self.root / "new"
        prior.mkdir()
        out.mkdir()
        for name in ("Meter.dll", "Meter.deps.json", "Meter.runtimeconfig.json", "libmeterprobe.so"):
            (prior / name).write_bytes(b"original")
        (prior / "count").write_text("summary: 51\n")
        (prior / "stderr").write_text("I refs: 51\n")
        (prior / "stdout").write_text(PASS + "MEASURE\n" + PASS)
        expected = dict(source="root", settings={}, fuel=1006, counts=[1234, 1, 0, 0])
        old = dict(expected, id="002", runner=meter["runner_hash"](prior), binary="build",
                   probe=meter["probe_hash"](prior), instructions=51)
        reuse = meter["reuse"]
        new = reuse(prior, out, old, expected, dict(id="009"))
        self.assertEqual((new["id"], new["reused"], new["instructions"]), ("009", str(prior.resolve()), 51))
        for changed in (dict(fuel=99), dict(settings={"RUN_TERMS": 5}), dict(source="other")):
            with self.assertRaisesRegex(ValueError, "differ"):
                reuse(prior, out, old, dict(expected, **changed), {})
        (prior / "stdout").write_text(PASS + "MEASURE\n" + PASS.replace("accepted", "rejected"))
        with self.assertRaisesRegex(ValueError, "accept"):
            reuse(prior, out, old, expected, {})

    def test_restore_checks_both_native_and_managed_files(self):
        d = self.root
        files = ["Meter.dll", "Meter.deps.json", "Meter.runtimeconfig.json", "libmeterprobe.so"]
        for name in files:
            (d / name).write_bytes(b"original")
        (d / "count").write_text("summary: 51\n")
        (d / "stderr").write_text("I refs: 51\n")
        prior = dict(runner=meter["runner_hash"](d), probe=meter["probe_hash"](d), instructions=51)
        folder = d / "copy"
        folder.mkdir()
        meter["restore"](d, folder, prior)
        for name in files:
            (d / name).write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "digest"):
                meter["restore"](d, folder, prior)
            (d / name).write_bytes(b"original")

    def test_replay_cli_needs_no_build_tools_and_records_new_sample(self):
        # Only a stand-in for Valgrind is available on PATH.
        script = Path(__file__).with_name("measure-batch.py")
        fixtures = runpy.run_path(str(script.with_name("test_trace_kernel.py")))
        session, old, new = (self.root / name for name in ("session", "old", "new"))
        frozen = session / "frozen"
        frozen.mkdir(parents=True)
        (session / "lock").touch()
        (session / "sample.ndjson").write_bytes(b"other")
        (frozen / "diesis.dll").write_bytes(b"trace")
        hooks = meter["trace"]["TRACE"].read_bytes() + meter["batch"]["SCRIPT"].read_bytes()
        base = dict(fixtures["sample"](), root=str(meter["trace"]["ROOT"]),
                    input=hashlib.sha256(b"other").hexdigest(), binary=meter["trace"]["fingerprint"](frozen),
                    instrument=hashlib.sha256(hooks).hexdigest())
        (session / "control.json").write_text(json.dumps(base))
        report = dict(control={k: base[k] for k in ("source", "lean", "instrument")}, version="vg", results=[])
        report["control"]["input"] = "original"
        for key in ("control", "001"):
            d = old / key
            d.mkdir(parents=True)
            for name in ("Meter.dll", "Meter.deps.json", "Meter.runtimeconfig.json", "libmeterprobe.so"):
                (d / name).write_text(key)
            (d / "count").write_text("summary: 45\n")
            (d / "stderr").write_text("I refs: 45\n")
            report["results"].append(dict(id=key, label=key, runner=meter["runner_hash"](d),
                                          probe=meter["probe_hash"](d), binary="saved", instructions=45, fuel=7,
                                          settings={}, source=base["source"] if key == "control" else "patch"))
        (old / "summary.json").write_text(json.dumps(report))
        vg = self.root / "valgrind"
        vg.write_text(f"""#!{sys.executable}
import sys
from pathlib import Path
if sys.argv[1:] == ["--version"]:
    print("vg")
    sys.exit()
assert Path(sys.argv[-1]).read_bytes() == b"other"
assert sys.argv[-3:-1] == ["dotnet", "Meter.dll"]
report = {fixtures["PASS"]!r}
if Path.cwd().name == "001":
    report = report.replace("1,006", "99")
print(report + "MEASURE\\n" + report)
Path("count").write_text("summary: 39\\n")
print("I refs: 39", file=sys.stderr)
""")
        vg.chmod(0o700)
        subprocess.run([sys.executable, "-B", script, session, old, new, "--jobs", "2", "--replay"],
                       env={"PATH": str(self.root)}, check=True, stdout=subprocess.PIPE)
        data = json.loads((new / "summary.json").read_text())
        self.assertEqual(data["control"]["input"], base["input"])
        self.assertEqual(data["replay"]["original"], report["control"])
        self.assertEqual([r["fuel"] for r in data["results"]], [1006, 99])
        snapshot = live["snapshot"](new, "control")
        self.assertTrue(snapshot["ready"])
        self.assertEqual(snapshot["pending"], {})
        self.assertEqual(snapshot["input"], base["input"])

        # The original replay would have to execute both runners. For this
        # repeat fail if the control even starts, and require fresh trial data.
        fast = self.root / "fast"
        vg.write_text(vg.read_text().replace("assert Path(sys.argv[-1])",
                                             'assert Path.cwd().name != "control"\nassert Path(sys.argv[-1])'))
        cmd = [sys.executable, "-B", script, session, old, fast, "--jobs", "2",
               "--replay", "--reuse-control", new]
        subprocess.run(cmd, env={"PATH": str(self.root)}, check=True, stdout=subprocess.PIPE)
        repeat = json.loads((fast / "summary.json").read_text())["results"]
        self.assertIn("reused", repeat[0])
        self.assertNotIn("reused", repeat[1])
        self.assertEqual(repeat[1]["fuel"], 99)
        for key, value, message in [("input", "different", "different target session"),
                                    ("probe", "changed", "Different replay control")]:
            bad = self.root / key
            bad.mkdir()
            altered = json.loads((new / "summary.json").read_text())
            (altered["control"] if key == "input" else altered["results"][0])[key] = value
            (bad / "summary.json").write_text(json.dumps(altered))
            attempt = cmd[:-1] + [bad]
            attempt[5] = self.root / (key + "-output")
            result = subprocess.run(attempt, env={"PATH": str(self.root)}, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(message, result.stderr)

        # The native check must also work when neither Valgrind nor the SDK exists.
        vg.unlink()
        dotnet = self.root / "dotnet"
        dotnet.write_text(f"""#!{sys.executable}
from pathlib import Path
import sys
assert sys.argv[1] == "Meter.dll"
assert Path(sys.argv[2]).read_bytes() == b"other"
report = {fixtures["PASS"]!r}
if Path.cwd().name == "001":
    print("  !! FIRST FAILURE: nested.app index=123/1234 [argument type mismatch]")
    sys.exit(1)
print(report + "MEASURE\\n" + report)
""")
        dotnet.chmod(0o700)
        out = self.root / "checks"
        command = [sys.executable, "-B", script, session, old, out, "--jobs", "2", "--check-only"]
        env = {"PATH": str(self.root)}
        self.assertEqual(subprocess.run(command, env=env, stderr=subprocess.PIPE).returncode, 2)
        run = subprocess.run(command + ["--replay"], env=env, stdout=subprocess.PIPE, text=True)
        self.assertEqual(run.returncode, 1)
        self.assertIn("nested.app", run.stdout)
        self.assertFalse((out / "summary.json").exists())
        with self.assertRaisesRegex(ValueError, "native checks"):
            live["snapshot"](out, "control")
        checks = json.loads((out / "checks.json").read_text())
        self.assertEqual(checks["input"], base["input"])
        control, failed = checks["results"]
        self.assertEqual(control["fuel"], 1006)
        self.assertNotIn("instructions", control)
        self.assertIn("error", failed)
        self.assertIn("123/1234", failed["first_failure"])

        # A bad runner is refused before Cachegrind. A passing runner must
        # reproduce the native fuel when instrumented.
        vg.write_text(f"""#!{sys.executable}
import sys
from pathlib import Path
if sys.argv[1:] == ["--version"]:
    print("vg")
    sys.exit()
Path("started").touch()
report = {fixtures["PASS"]!r}.replace("1,006", "1,007")
print(report + "MEASURE\\n" + report)
""")
        vg.chmod(0o700)
        gated = self.root / "gated"
        run = subprocess.run([sys.executable, "-B", script, session, old, gated, "--jobs", "2",
                              "--replay", "--preflight"], env=env, stdout=subprocess.PIPE, text=True)
        self.assertEqual(run.returncode, 1)
        self.assertFalse((gated / "001/started").exists())
        self.assertTrue((gated / "control/started").exists())
        control, failed = json.loads((gated / "summary.json").read_text())["results"]
        self.assertEqual(control["preflight_fuel"], 1006)
        self.assertIn("fuel", control["error"])
        self.assertIn("nested.app", failed["first_failure"])

    def test_direct_campaign_needs_only_git_and_archived_measurements(self):
        script = Path(__file__).with_name("campaign.py")
        fixtures = runpy.run_path(str(script.with_name("test_trace_kernel.py")))
        session, archive, out = (self.root / n for n in ("session", "archive", "campaign"))
        frozen = session / "frozen"
        frozen.mkdir(parents=True)
        (session / "lock").touch()
        (session / "sample.ndjson").write_bytes(b"sample")
        (frozen / "diesis.dll").write_bytes(b"trace")
        hooks = meter["trace"]["TRACE"].read_bytes() + meter["batch"]["SCRIPT"].read_bytes()
        tree = self.root / "tree"
        tree.mkdir()
        info = meter["trace"]["snapshot"](tree, None)
        base = dict(fixtures["sample"](), **info, settings={}, root=str(meter["trace"]["ROOT"]),
                    input=hashlib.sha256(b"sample").hexdigest(), binary=meter["trace"]["fingerprint"](frozen),
                    instrument=hashlib.sha256(hooks).hexdigest())
        (session / "control.json").write_text(json.dumps(base))
        change = self.root / "change.diff"
        change.write_text("--- /dev/null\n+++ b/src/Example.cs\n@@ -0,0 +1 @@\n+// trial\n")
        (tree / "src/Example.cs").write_text("// trial\n")
        trial = meter["trace"]["fingerprint"](tree)
        control = {k: base[k] for k in ("source", "lean", "instrument", "input", "binary")}
        rows = []
        for slot, source, fuel, count in [("control", base["source"], 1006, 80), ("009", trial, 1007, 70)]:
            folder = archive / slot
            folder.mkdir(parents=True)
            for name in ("Meter.dll", "Meter.deps.json", "Meter.runtimeconfig.json", "libmeterprobe.so"):
                (folder / name).write_text(slot)
            report = fixtures["PASS"].replace("1,006", str(fuel))
            (folder / "stdout").write_text(report + "MEASURE\n" + report)
            (folder / "stderr").write_text(f"I refs: {count}")
            (folder / "count").write_text(f"summary: {count}\n")
            rows.append(dict(id=slot, source=source, settings={}, instructions=count, fuel=fuel,
                             binary="build", runner=meter["runner_hash"](folder), probe=meter["probe_hash"](folder)))
        saved = archive / "summary.json"
        saved.write_text(json.dumps(dict(control=control, results=rows, version="vg")))
        (self.root / "git").symlink_to(shutil.which("git"))

        def run(dest):
            return subprocess.run([sys.executable, "-B", script, session, dest, "--jobs", "1", "--depth", "1",
                                   "--direct", "--cache-only", "--measure-cache", archive, "--patch", change],
                                  env={"PATH": str(self.root)}, stdout=subprocess.PIPE, text=True)
        self.assertEqual(run(out).returncode, 0)
        self.assertFalse((out / "sources/001/trace.json").exists())
        result, = json.loads((out / "result.json").read_text())["ranking"]
        self.assertEqual((result["saved"], result["fuel_delta"], result["reused"]), (10, 1, True))
        miner = runpy.run_path(str(script.with_name("mine-batch.py")))
        self.assertEqual(miner["discover"](out), [(out / "sources", out / "measure")])
        (tree / "src/Example.cs").unlink()
        measured = json.loads((out / "measure/summary.json").read_text())
        recovered, _ = miner["collect"](out / "sources", out / "measure", tree, {}, measured)
        self.assertEqual(recovered["001"]["members"], (hashlib.sha256(change.read_bytes()).hexdigest(),))
        rows[1]["fuel"] += 1
        saved.write_text(json.dumps(dict(control=control, results=rows, version="vg")))
        bad = self.root / "bad"
        self.assertEqual(run(bad).returncode, 1)
        self.assertIn("fuel", json.loads((bad / "result.json").read_text())["failures"]["001"]["error"])

    def test_count_checks_cachegrind_totals(self):
        count = meter["count"]
        (self.root / "stderr").write_text("==17== I refs:       1,980\n")
        output = self.root / "count"
        output.write_text("summary: 1980\n")
        self.assertEqual(count(self.root), 1980)
        for text in ["", "summary: 1979", "summary: 1980 19", "summary: 1980\nsummary: 1980"]:
            output.write_text(text)
            with self.assertRaises(ValueError):
                count(self.root)

    def test_restages_each_member_and_authenticates_final_source(self):
        source = self.root / "source"
        trial = self.root / "trial"
        source.mkdir()
        trial.mkdir()
        (source / "a").write_text("old\n")
        paths = []
        for i, (old, new) in enumerate([("old", "mid"), ("mid", "new")]):
            path = self.root / f"{i}.patch"
            path.write_text(f"--- a/a\n+++ b/a\n@@ -1 +1 @@\n-{old}\n+{new}\n")
            paths.append(path)
        with redirect_stdout(StringIO()):
            digest, patch = meter["batch"]["apply_group"](source, trial, paths)
        (source / "a").write_text("old\n")
        with (self.root / "log").open("w") as log:
            def stage(n, **data):
                work = self.root / f"w{n}"
                work.mkdir()
                return meter["stage_trial"](trial, data, source, work, log)
            self.assertEqual((stage(1, source=digest, patch=patch) / "a").read_text(), "new\n")
            with self.assertRaisesRegex(ValueError, "source"):
                stage(2, source="stale", patch=patch)
            with self.assertRaisesRegex(ValueError, "digest"):
                stage(3, source=digest, patch="stale")
            manifest = trial / "members.json"
            manifest.write_text(manifest.read_text().replace('"sha256": "', '"sha256": "0'))
            with self.assertRaisesRegex(ValueError, "member"):
                stage(4, source=digest, patch=patch)


if __name__ == "__main__":
    unittest.main()
