"""Exercise patch export from an unfinished campaign with a common baseline."""

import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

tool = runpy.run_path(str(Path(__file__).with_name("share-wins.py")))
trace = tool["meter"]["trace"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def delta(old, new):
    return f"--- a/src/x\n+++ b/src/x\n@@ -1 +1 @@\n-{old}\n+{new}\n".encode()


def snapshot(path, revision):
    (path / "src").mkdir()
    (path / "src/x").write_text("start\n")
    return dict(source=trace["fingerprint"](path))


class ShareTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.dest = root / "published"
        self.campaign = root / "campaign"
        self.campaign.mkdir()
        tree = root / "tree"
        tree.mkdir()
        self.session = dict(counts=[1, 0, 0, 0], lean="test", input="sample", instrument="test", revision="rev",
                            source=snapshot(tree, "rev")["source"])
        plan = dict(reference="001", groups={"002": ["lost-original"], "003": ["other"], "004": ["slow"]})
        (self.campaign / "plan.json").write_text(json.dumps(plan))
        self.report = dict(input="sample", ready=True, rows=[], failed={}, pending={"005": {}})
        for k, saved in [("001", 0), ("002", 5), ("003", 2), ("004", -1)]:
            (tree / "src/x").write_text(k + "\n")
            identity = trace["fingerprint"](tree)
            row = dict(id=k, source=identity, saved=saved, fuel=1, settings={})
            self.report["rows"].append(row)
            if saved < 0:
                continue
            trial = self.campaign / "sources" / k
            trial.mkdir(parents=True)
            chunks = [delta("start", "001")]
            if k != "001":
                chunks.append(delta("001", k))
            raw = b"".join(chunks)
            (trial / "idea.diff").write_bytes(raw)
            (trial / "members.json").write_text(json.dumps([dict(size=len(c), sha256=digest(c)) for c in chunks]))
            spec = dict(self.session, source=identity, patch=digest(raw), settings={})
            (trial / "source.json").write_text(json.dumps(spec))

    def export(self):
        with patch.dict(tool["live"], snapshot=lambda *args: self.report), patch.dict(trace, snapshot=snapshot):
            return tool["share"](self.campaign, self.session, self.dest)

    def test_relative_to_reference_with_all_positive_trials(self):
        wins, failed = self.export()
        self.assertEqual([r["id"] for r in wins], ["002", "003"])
        self.assertFalse(failed)
        for row in wins:
            raw = (self.dest / row["patch"]).read_bytes()
            self.assertEqual(row["sha256"], digest(raw))
            self.assertIn(b"-001\n", raw)
            self.assertNotIn(b"-start\n", raw)
        self.assertIn("005", json.loads((self.dest / "wins.json").read_text())["pending"])
        with self.assertRaisesRegex(ValueError, "fresh"):
            self.export()

    def test_tampering_prevents_even_partial_export(self):
        (self.campaign / "sources/003/idea.diff").write_text("changed")
        with self.assertRaisesRegex(ValueError, "digest changed"):
            self.export()
        self.assertFalse(self.dest.exists())

    def test_runtime_setting_or_missing_reference_never_exported(self):
        self.report["rows"][1]["settings"] = {"X": 1}
        with self.assertRaisesRegex(ValueError, "Only source"):
            self.export()
        self.report["ready"] = False
        with self.assertRaisesRegex(ValueError, "reference"):
            self.export()
        self.assertFalse(self.dest.exists())


if __name__ == "__main__":
    unittest.main()
