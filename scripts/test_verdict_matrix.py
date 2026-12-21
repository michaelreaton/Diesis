"""Regression checks for repeated, malformed and contradictory checker outcomes."""

import contextlib
import hashlib
import io
import json
from pathlib import Path
import runpy
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

tool = runpy.run_path(str(Path(__file__).with_name("verdict-matrix.py")))
parse, diagnose = tool["evidence"], tool["diagnose"]
GOOD = """Checked   1,002
Assumed   4
Failed    0
Budget    0
VERDICT   accepted: every declaration was checked
"""
BAD = GOOD.replace("Failed    0", "Failed    1").replace("accepted:", "rejected:")
MALFORMED = "REJECTED  the export is not well formed: MalformedJson"


class VerdictTests(unittest.TestCase):
    def test_exit_code_does_not_override_report(self):
        for status, report in [(1, GOOD), (2, BAD), (2, GOOD), (0, GOOD + BAD), (0, GOOD + "VERDICT ?"),
                               (0, GOOD + MALFORMED), (1, ""), (1, BAD + MALFORMED), (1, MALFORMED + "\n" + MALFORMED),
                               (0, GOOD.replace("Budget    0", "Budget    1")), (0, GOOD + "Checked 1"),
                               (1, BAD.replace("Failed    1", "Failed    0")), (75, BAD), (-9, "")]:
            with self.subTest(code=status, report=report), self.assertRaises(ValueError):
                parse(status, report)
        with self.assertRaisesRegex(ValueError, "profile"):
            parse(2, "DECLINED  BadHeader")

    def test_matching_rejections_can_hide_a_regression(self):
        ok, bad, invalid = parse(0, GOOD), parse(1, BAD), parse(1, MALFORMED)
        self.assertEqual(ok["counts"]["Checked"], 1002)
        self.assertEqual(diagnose("reject", invalid, invalid), "match")
        self.assertEqual(diagnose("reject", invalid, bad), "verdict changed")
        self.assertEqual(diagnose("reject", ok, ok), "wrong verdict")
        self.assertEqual(diagnose("either", ok, bad), "verdict changed")
        self.assertEqual(diagnose("accept", ok, {"error": "missing"}), "missing reference")
        changed = parse(0, GOOD.replace("1,002", "1,001"))
        self.assertEqual(diagnose("accept", changed, ok), "counts changed")

    def test_offline_audit_does_not_need_builds_or_original_exports(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            manifest = root / "cases.tsv"
            (root / "a.log").write_text(GOOD)
            (root / "b.log").write_text(BAD)
            manifest.write_text("test\texpected\tsha256\tpath\texit\tlog\n" +
                                f"good\taccept\t{'a'*64}\told.ndjson\t0\ta.log\n" +
                                f"broken\treject\t{'b'*64}\tother.ndjson\t2\tb.log\n" +
                                f"missing\treject\t{'c'*64}\tmore.ndjson\t1\tc.log\n")
            args = SimpleNamespace(manifest=manifest, output=root / "results", only=[])
            with patch.object(tool["subprocess"], "run", side_effect=AssertionError), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertTrue(tool["audit"](args))
            pending = tool["cases"](args.output / "failures.tsv", [])
            self.assertEqual([r["test"] for r in pending], ["broken", "missing"])
            self.assertEqual(pending[0]["path"], str(root / "other.ndjson"))
            self.assertEqual(pending[0]["sha256"], "b"*64)
            with self.assertRaises(FileExistsError):
                tool["audit"](args)
            manifest.write_text(manifest.read_text() + manifest.read_text().splitlines()[-1] + "\n")
            with self.assertRaisesRegex(ValueError, "Duplicate"):
                tool["cases"](manifest, [])

    def test_failure_manifest_replays_only_the_bad_case_and_checks_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            manifest = root / "cases.tsv"
            sample = root / "a file"
            sample.write_bytes(b"input")
            digest = hashlib.sha256(sample.read_bytes()).hexdigest()
            manifest.write_text("test\texpected\tsha256\tpath\n" +
                                "".join(f"{k}\taccept\t{digest}\ta file\n" for k in ["one", "two"]))
            args = SimpleNamespace(manifest=manifest, session=root / "session", only=[], jobs=1, workers=8,
                                   build=[("release", root / "old", "001"), ("new", root / "new", "002")],
                                   output=root / "out")
            calls = []
            def simulate(cmd, *, stdout, **kwargs):
                calls.append(cmd)
                self.assertEqual(Path(cmd[3]).read_bytes(), b"input")
                stdout.write(GOOD.encode())
                return SimpleNamespace(returncode=2 if len(calls) == 4 else 0)

            def restore(saved, dest, row):
                (dest / "Meter.runtimeconfig.json").write_text("{}")

            def snapshot(folder, key, session):
                return dict(ready=True, rows=[dict(id=key, settings={})])

            with patch.dict(tool["meter"]["batch"], control=lambda session: dict(lean="test")), \
                    patch.dict(tool["status"], snapshot=snapshot), patch.dict(tool["meter"], restore=restore), \
                    patch.object(tool["subprocess"], "run", simulate), contextlib.redirect_stdout(io.StringIO()):
                self.assertTrue(tool["run"](args))
                data = [json.loads(s) for s in (args.output / "results.jsonl").read_text().splitlines()]
                self.assertEqual(data[1]["results"][1]["reason"], "invalid run")
                args.manifest = args.output / "failures.tsv"
                self.assertEqual([r["test"] for r in tool["cases"](args.manifest, [])], ["two"])
                args.output = root / "again"
                self.assertFalse(tool["run"](args))
                self.assertEqual(len(calls), 6)
                args.output = root / "changed"
                sample.write_bytes(b"other")
                with self.assertRaisesRegex(ValueError, "Input changed"):
                    tool["run"](args)
                self.assertEqual(len(calls), 6)
                with self.assertRaisesRegex(ValueError, "unknown"):
                    tool["cases"](manifest, ["absent"])


if __name__ == "__main__":
    unittest.main()
