"""Run with python3 -B scripts/test_trace_batch.py."""

from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).with_name("trace-batch.py")
batch = runpy.run_path(str(SCRIPT))
trace = batch["trace"]
fixtures = runpy.run_path(str(SCRIPT.with_name("test_trace_kernel.py")))


class BatchTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.session = self.root / "session"
        frozen = self.session / "frozen"
        frozen.mkdir(parents=True)
        (self.session / "lock").touch()
        (self.session / "sample.ndjson").write_bytes(b"export")
        (frozen / "diesis.dll").write_bytes(b"binary")
        self.data = fixtures["sample"]()
        self.data.update(root=str(trace["ROOT"]), input=hashlib.sha256(b"export").hexdigest(),
                         binary=trace["fingerprint"](frozen), direct_unfold=True,
                         instrument=hashlib.sha256(trace["TRACE"].read_bytes() +
                             batch["SCRIPT"].read_bytes()).hexdigest())
        self.control = self.session / "control.json"
        self.control.write_text(json.dumps(self.data))

    def test_sample_reuses_only_the_binary_and_computes_fresh_counts(self):
        self.data["settings"] = {}
        self.control.write_text(json.dumps(self.data))
        sample = self.root / "other.ndjson"
        sample.write_bytes(b"new input")
        args = SimpleNamespace(session=self.session, export=sample, output=self.root / "next", prefix=None)
        def execute(binary, path, settings):
            self.assertEqual(binary, args.output / "frozen")
            self.assertEqual(path.read_bytes(), b"new input")
            self.assertEqual(settings, {})
            return fixtures["PASS"].replace("1,006", "123")
        with patch.dict(trace, execute=execute, build_trace=lambda *a: self.fail("Unexpected build")), \
                redirect_stdout(StringIO()):
            batch["sample"](args)
            with self.assertRaises(FileExistsError):
                batch["sample"](args)
        new = batch["control"](args.output)
        self.assertEqual(new["fuel"], 123)
        self.assertEqual(new["binary"], self.data["binary"])
        self.assertNotEqual(new["input"], self.data["input"])
        self.assertTrue((args.output / "lock").exists())
        self.assertEqual(batch["control"](self.session), self.data)

    def test_base_survives_every_omission(self):
        base, a, b = [self.root / name for name in ("base", "a", "b")]
        args = SimpleNamespace(base_patch=base, set=[], together=[], patch=[], bundle=[[a, b]], ablate=True)
        trials = batch["trials"](args)
        self.assertEqual([t[1] for t in trials], [(base,), (base, a, b), (base, b), (base, a)])
        self.assertEqual(trials[2][2], {"full": "002", "omitted": "a"})
        args.patch = [base]
        with self.assertRaisesRegex(ValueError, "repeat"):
            batch["trials"](args)
        args.patch, args.set = [], ["RUN_TERMS=1"]
        with self.assertRaisesRegex(ValueError, "source trials"):
            batch["trials"](args)

    def test_model_counts_all_probes_even_when_they_miss(self):
        estimate = batch["estimate"]
        self.assertEqual(estimate(1000, 25, 40, 10), (0, 25))
        self.assertEqual(estimate(1000, 0, 40, 10), (-10000, 25))
        self.assertEqual(estimate(1000, 100, 40, 10), (30000, 25))
        for rate, saved, cost in [(101, 1, 0), (-1, 1, 0), (20, 0, 0), (0, 1, -1),
                                  (float("nan"), 1, 1), (50, float("inf"), 1)]:
            with self.assertRaises(ValueError):
                estimate(1, rate, saved, cost)

    def test_index_retains_identity_and_allows_a_removed_edge(self):
        compact = self.root / "index.json"
        batch["index"](SimpleNamespace(report=self.control, output=compact))
        self.assertEqual(batch["edges"](compact), batch["edges"](self.control))
        with self.assertRaises(FileExistsError):
            batch["index"](SimpleNamespace(report=self.control, output=compact))
        other = self.root / "other.json"
        self.data["edge"]["Other>Eval"] = self.data["edge"].pop("Eval>Eval")
        other.write_text(json.dumps(self.data))
        args = SimpleNamespace(report=compact, candidate=other, hit_rate=None,
                               edge="Eval>Eval", metric="calls", saved=10, cost=1, instructions=6300)
        output = StringIO()
        with redirect_stdout(output):
            batch["offline"](args)
        self.assertIn("+63", output.getvalue())
        self.assertIn("+1.000%", output.getvalue())
        for key in batch["IDENTITY"]:
            other.write_text(json.dumps(dict(self.data, **{key: [3, 2, 0, 0]})))
            with self.assertRaisesRegex(ValueError, key):
                batch["offline"](args)

    def test_control_rejects_changed_input_or_binary(self):
        batch["control"](self.session)
        for path in ["sample.ndjson", "frozen/diesis.dll"]:
            file = self.session / path
            saved = file.read_bytes()
            file.write_bytes(b"replacement")
            with self.assertRaisesRegex(ValueError, "Session mismatch"):
                batch["control"](self.session)
            file.write_bytes(saved)

    def test_displacement_and_identity(self):
        after = json.loads(self.control.read_text())
        after["edge"]["Eval>Other"] = after["edge"].pop("Eval>Eval")
        self.assertEqual(batch["changes"](self.data, after, "calls", {"Eval>Eval"}),
                         (-7, 7, "Eval>Other", 7))
        after["input"] = "different"
        with self.assertRaisesRegex(ValueError, "input"):
            batch["changes"](self.data, after, "calls", {"Eval>Eval"})

    def test_score_matches_by_source_and_settings_and_marks_misleading_savings(self):
        def row(tag, source, n, fuel=8, **settings):
            return dict(id=tag, label=tag, source=source, fuel=fuel, settings=settings, instructions=n)
        def report(*trials):
            return dict(version="3.26", control=dict(source="base", input="first"),
                        results=[row("control", "base", 100, 9), *trials])
        a = report(row("a", "x", 80), row("b", "y", 90), row("c", "base", 65, RUN_TERMS=1))
        b = report(row("b", "x", 110), row("a", "y", 94), row("c", "base", 70, RUN_TERMS=2))
        self.assertEqual(batch["scores"]([a, b])[0]["status"], "one input")
        b["control"]["input"] = "second"
        rows = batch["scores"]([a, b])
        self.assertEqual([r["status"] for r in rows], ["lower on all", "mixed", "incomplete", "incomplete"])
        self.assertEqual([r["label"] for r in rows], ["b", "a", "c", "c"])
        self.assertTrue(rows[1]["samples"][1][1])
        self.assertFalse(rows[0]["samples"][1][1])
        self.assertEqual(len(rows[-1]["samples"]), 1)
        for changed in [dict(b, version="3.25"), dict(b, control=dict(source="other"))]:
            with self.assertRaisesRegex(ValueError, "Different"):
                batch["scores"]([a, changed])

    def test_ablation_compares_each_group_with_its_own_complete_trial(self):
        ideas = []
        batch["add_group"](ideas, ["RUN_TERMS=1", "PROOF_ARGUMENTS=0"], True, runtime=True)
        batch["add_group"](ideas, (Path("a"), Path("b"), Path("c")), True)
        self.assertEqual(ideas[0][0], {"RUN_TERMS": 1, "PROOF_ARGUMENTS": 0})
        self.assertEqual(ideas[1][0], {"PROOF_ARGUMENTS": 0})
        self.assertEqual(ideas[5][1], (Path("a"), Path("c")))
        rows = [dict(id=f"{i:03}", delta=dict(calls=-i), **meta)
                for i, (_, _, meta) in enumerate(ideas, 1)]
        del rows[0]["delta"]
        del rows[6]["delta"]
        batch["compare_groups"](rows)
        self.assertEqual(rows[5]["omitted"], "b")
        self.assertEqual(rows[5]["vs_full"], {"calls": -2})
        for i in [0, 1, 2, 3, 6]:
            self.assertNotIn("vs_full", rows[i])
        for group in [["RUN_TERMS=1", "RUN_TERMS=2"], ["RUN_TERMS=0,1"]]:
            with self.assertRaises(ValueError):
                batch["add_group"]([], group, True, runtime=True)
        with self.assertRaises(ValueError):
            batch["add_group"]([], (Path("a"), Path("a")), False)

    def test_patch_members_must_each_apply_and_cache_must_match_source(self):
        source = self.root / "base"
        source.mkdir()
        paths = []
        for name in ["a", "b"]:
            (source / name).write_text("old\n")
            path = self.root / (name + ".patch")
            path.write_text(f"--- a/{name}\n+++ b/{name}\n@@ -1 +1 @@\n-old\n+new\n")
            paths.append(path)
        bad = self.root / "bad.patch"
        bad.write_text("trailing junk\n")
        worker = batch["worker"]
        for n, group in enumerate([[paths[0], bad], [paths[0], paths[0]]]):
            failed = worker(self.session, self.root / str(n), {}, group, source, "abc", {})
            self.assertEqual(failed["error"], "CalledProcessError")
        with patch.dict(trace, build_trace=lambda *a: self.session / "frozen",
                        execute=lambda *a: fixtures["PASS"]):
            row = worker(self.session, self.root / "002", {}, paths, source, "abc", {})
        self.assertEqual(row["delta"]["calls"], 0)
        self.assertEqual((source / "a").read_text(), "old\n")
        summary = dict(control=self.data, results=[row])
        (self.root / "summary.json").write_text(json.dumps(summary))
        cache = batch["previous"](self.root, self.data)
        hit = worker(self.session, self.root / "003", {}, paths, source, "abc", cache)
        self.assertIn("reused", hit)
        reordered = worker(self.session, self.root / "005", {}, paths[::-1], source, "abc", cache)
        self.assertIn("reused", reordered)
        applied = json.loads((self.root / "005/trace.json").read_text())
        self.assertEqual(applied["patch"], hashlib.sha256(
            paths[1].read_bytes() + paths[0].read_bytes()).hexdigest())
        (source / "extra").write_text("changed")
        stale = worker(self.session, self.root / "004", {}, paths, source, "abc", cache)
        self.assertEqual(stale["error"], "ValueError")
        with self.assertRaisesRegex(ValueError, "same control"):
            batch["previous"](self.root, dict(self.data, binary="modified"))

    def test_parallel_failures_keep_independent_reports_and_frozen_control(self):
        # A stand-in checker asserts that runtime trials never invoke the compiler.
        cmd = self.root / "dotnet"
        cmd.write_text(f"""#!{sys.executable}
import os, sys
assert sys.argv[1] == "diesis.dll"
value = os.environ["DIESIS_RUN_TERMS"]
print("native stderr " + value, file=sys.stderr)
if value == "1":
    sys.exit(3)
print({fixtures['PASS']!r}.replace("1,006", "1,001" if value == "2" else "1,006"))
""")
        cmd.chmod(0o700)
        out = self.root / "results"
        original = self.control.read_bytes()
        env = dict(PATH=str(self.root), HOME=str(self.root))
        result = subprocess.run([sys.executable, "-B", SCRIPT, "run", self.session, out,
                                 "--set", "RUN_TERMS=0,1,2", "--rank", "fuel", "--jobs", "2"],
                                env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        rows = json.loads((out / "summary.json").read_text())["results"]
        self.assertEqual([r["id"] for r in rows], ["003", "001", "002"])
        self.assertEqual(rows[0]["delta"]["fuel"], -5)
        self.assertNotIn("delta", rows[2])
        for i in range(3):
            folder = out / f"{i+1:03}"
            self.assertIn(f"native stderr {i}", (folder / "log").read_text())
            self.assertEqual((folder / "trace.json").exists(), i != 1)
        self.assertEqual(self.control.read_bytes(), original)
        self.assertFalse((self.session / "trials.jsonl").exists())

    def test_cache_only_never_runs_a_missing_patch_or_setting(self):
        source = self.root / "src"
        source.mkdir()
        (source / "x").write_text("old\n")
        p = self.root / "x.diff"
        p.write_text("--- a/x\n+++ b/x\n@@ -1 +1 @@\n-old\n+new\n")
        with patch.dict(trace, build_trace=lambda *a: self.fail("built"),
                        execute=lambda *a: self.fail("ran")):
            for params, group in [({}, [p]), ({"RUN_TERMS": 128}, None)]:
                with self.subTest(params=params), tempfile.TemporaryDirectory() as out:
                    row = batch["worker"](self.session, Path(out) / "001", params, group,
                                          source, "rev", {}, cache_only=True)
                    self.assertEqual(row["error"], "LookupError")
                    self.assertNotIn("reused", row)


if __name__ == "__main__":
    unittest.main()
