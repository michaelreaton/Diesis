"""Live rankings must never turn a partial or failed check into a speedup."""

import json
from pathlib import Path
import runpy
import tempfile
import unittest

status = runpy.run_path(str(Path(__file__).with_name("batch-status.py")))
meter = status["meter"]
PASS = runpy.run_path(str(Path(__file__).with_name("test_measure_batch.py")))["PASS"]


class StatusTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.schedule = dict(input="sample", source="base", lean="4.38", counts=[1234, 1, 0, 0],
                             fuel=1006, version="test", check_only=False,
                             trials=[dict(id=k, label=k) for k in ("control", "001", "002", "003")])
        (self.root / "schedule.json").write_text(json.dumps(self.schedule))
        self.log = self.root / "results.jsonl"

    def record(self, key, count, fuel=1006, **extras):
        folder = self.root / key
        folder.mkdir()
        for f in ("libmeterprobe.so", "Meter.dll", "Meter.runtimeconfig.json", "Meter.deps.json"):
            (folder / f).write_text(key)
        report = PASS.replace("1,006", str(fuel))
        (folder / "stdout").write_text(report + "\nMEASURE\n" + report)
        (folder / "count").write_text(f"summary: {count}\n")
        (folder / "stderr").write_text(f"I refs: {count}\n")
        row = dict(id=key, label=key, source="base" if key == "control" else key, instructions=count,
                   fuel=fuel, runner=meter["runner_hash"](folder), probe=meter["probe_hash"](folder), **extras)
        with self.log.open("a") as stream:
            print(json.dumps(row), file=stream)

    def read(self):
        return status["snapshot"](self.root, "001")

    def test_out_of_order_and_incomplete_last_line(self):
        self.record("002", 120, 940)
        early = self.read()
        self.assertFalse(early["ready"])
        self.assertNotIn("saved", early["rows"][0])
        self.record("001", 100, reused="original")
        with self.log.open("a") as stream:
            stream.write('{"id":"003"')
        r = self.read()
        self.assertTrue(r["ready"])
        self.assertEqual(set(r["pending"]), {"003", "control"})
        self.assertTrue(r["rows"][0]["reused"])
        self.assertTrue(r["rows"][1]["opposite_sign"])
        self.assertEqual(r["rows"][1]["saved_pct"], -20)
        with self.log.open("a") as stream:
            stream.write(',"error":"failed","first_failure":"bad proof"}\n')
        self.assertEqual(self.read()["failed"], {"003": "bad proof"})

    def test_changed_evidence_is_excluded_individually(self):
        self.record("001", 100)
        self.record("002", 20)
        self.record("003", 10)
        (self.root / "002/count").write_text("summary: 19\n")
        (self.root / "003/stdout").write_text(PASS)
        result = self.read()
        self.assertEqual(set(result["failed"]), {"002", "003"})
        self.assertEqual([r["id"] for r in result["rows"]], ["001"])
        (self.root / "001/libmeterprobe.so").write_text("bad")
        self.assertFalse(self.read()["ready"])

    def test_refuse_duplicate_and_unknown_slots(self):
        self.record("001", 120)
        line = self.log.read_text()
        self.log.write_text(line + line)
        with self.assertRaises(ValueError):
            self.read()
        self.log.write_text('{"id":"../escape"}\n')
        with self.assertRaises(ValueError):
            self.read()

    def test_stages_and_replay_sample(self):
        folder = self.root / "001"
        folder.mkdir()
        for name, state in [("preflight.stdout", "preflight"), ("stdout", "first pass")]:
            (folder / name).write_text(PASS)
            self.assertEqual(self.read()["pending"]["001"]["stage"], state)
        (folder / "stdout").write_text(PASS + "\nMEASURE\n")
        self.assertEqual(self.read()["pending"]["001"]["stage"], "second pass")
        with self.assertRaisesRegex(ValueError, "different session"):
            status["snapshot"](self.root, "001", dict(input="other"))


if __name__ == "__main__":
    unittest.main()
