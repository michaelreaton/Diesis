"""Offline discovery of patch effects in independent trace batches."""

import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

tool = runpy.run_path(str(Path(__file__).with_name("mine-batch.py")))
fixtures = runpy.run_path(str(Path(__file__).with_name("test_trace_kernel.py")))


def rows(*samples):
    return {key: dict(id=key, members=tuple(names), instructions=n) for key, names, n in
            [("control", "", 100), *samples]}


def edit(name, value):
    return f"--- a/{name}\n+++ b/{name}\n@@ -1 +1 @@\n-old\n+{value}\n".encode()


class MineTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source = self.root / "source"
        self.source.mkdir()
        for name in ("a", "b", "c"):
            (self.source / name).write_text("old\n")

    def test_isolate_recovers_one_file_change_and_marks_reversed_repeat(self):
        snaps = tool["Snapshots"]()
        snaps.capture("first", self.source)
        file = self.source / "a"
        file.write_bytes(b"no newline")
        snaps.capture("second", self.source)
        (self.source / "b").write_text("changed\n")
        snaps.capture("third", self.source)
        self.assertIsNone(snaps.difference("first", "third"))
        self.assertIsNone(snaps.difference("first", "first"))
        first = dict(id="001", source="first", instructions=100)
        second = dict(id="002", source="second", instructions=90)
        pairs = tool["isolate"](snaps, {"B1": {"control": first, "002": second},
                                        "B2": {"control": first, "002": dict(second, instructions=120)}},
                                {"B1": {"reused": {"001": "old"}}, "B2": {"reused": {}}}, self.root)
        self.assertEqual([(p["saved"], p["reused"], p["mixed"]) for p in pairs],
                         [(10, True, True), (20, False, True)])
        self.assertEqual([p["before"] for p in pairs], ["001", "002"])
        file.write_text("old\n")
        for pair, expected in zip(pairs, (b"no newline", b"old\n")):
            subprocess.run(["git", "apply", "--no-index", self.root / pair["patch"]],
                           cwd=self.source, check=True)
            self.assertEqual(file.read_bytes(), expected)

    def test_isolate_add_delete_and_separate_batches(self):
        snaps = tool["Snapshots"]()
        snaps.capture("old", self.source)
        name = Path("new folder/file name")
        (self.source / name).parent.mkdir()
        (self.source / name).write_bytes(b"added\n")
        snaps.capture("new", self.source)
        self.assertEqual(snaps.difference("old", "new"), name)
        self.assertIn(b"new file", snaps.delta("old", "new", name))
        self.assertIn(b"deleted file", snaps.delta("new", "old", name))
        separate = {k: {"control": dict(id="control", source=k, instructions=n)}
                    for k, n in [("old", 1), ("new", 2)]}
        self.assertEqual(tool["isolate"](snaps, separate, {}, self.root), [])

    def test_fixed_base_exposes_loss_hidden_by_old_control(self):
        data = rows(("001", "x", 80), ("002", "xa", 70), ("003", "xb", 85), ("004", "xab", 72))
        data["001"]["source"] = "fixed"
        subset = tool["relative_to"](data, dict(sha256="x", source="fixed"))
        effects, bundles = tool["evidence"]({"run": subset})
        self.assertEqual(set(effects), {"a", "b"})
        self.assertEqual(bundles[("b",)][0]["change"], 5/80)
        self.assertEqual(effects["a"][0]["without"], "001")
        pair, = tool["interactions"]({"run": subset})
        self.assertEqual((pair["saved"], pair["beyond_best"], pair["extra"]), (8, -2, 3))
        self.assertEqual(data["004"]["members"], ("x", "a", "b"))

    def test_missing_ambiguous_or_mixed_base_is_refused(self):
        base = dict(sha256="x", source="fixed")
        for trials in [[("1", "xa", 80)], [("1", "x", 80), ("2", "x", 90)],
                       [("1", "x", 80), ("2", "ax", 70)], [("1", "x", 80), ("2", "xax", 70)]]:
            data = rows(*trials)
            for row in data.values():
                row["source"] = "fixed"
            with self.assertRaisesRegex(ValueError, "base"):
                tool["relative_to"](data, base)

    def test_interactions_require_unambiguous_singles_in_same_run(self):
        a = rows(("1", "a", 90), ("2", "ab", 85))
        b = rows(("1", "b", 90), ("2", "a", 90), ("3", "ba", 85))
        pair, = tool["interactions"]({"a": a, "b": b})
        self.assertEqual((pair["batch"], pair["extra"], pair["beyond_best"]), ("b", -5, 5))
        b["4"] = dict(b["1"], id="4")
        self.assertEqual(list(tool["interactions"]({"b": b})), [])

    def test_context_is_ordered_and_never_crosses_measurement_runs(self):
        a = rows(("001", "abc", 105), ("002", "ac", 120), ("003", "ca", 97))
        b = rows(("001", "bc", 120))
        effects, _ = tool["evidence"]({"first": a, "second": b})
        self.assertEqual(set(effects), {"b"})
        item, = effects["b"]
        self.assertTrue(item["losing"])
        self.assertEqual((item["delta"], item["without"]), (-15, "002"))

    def test_winning_subsets_merge_and_conflicts_are_explicit(self):
        trials = rows(("001", "ab", 90), ("002", "dc", 88))
        patches = {k: ("same-name.diff", edit(k if k != "d" else "a", k)) for k in "abcd"}
        selected, decisions, digest = tool["propose"](
            self.source, patches, *tool["evidence"]({"one": trials}), self.root)
        self.assertEqual(selected, ["d", "c", "b"])
        self.assertIn("conflict", decisions["a"])
        self.assertEqual([p.read_bytes() for p in sorted(self.root.glob("*.diff"))],
                         [patches[k][1] for k in selected])
        self.assertNotEqual(digest, tool["trace"]["fingerprint"](self.source))
        self.assertEqual((self.source / "a").read_text(), "old\n")

    def test_mixed_marginal_results_block_a_change_even_in_a_winning_bundle(self):
        a = rows(("1", "ab", 85), ("2", "b", 90))
        b = rows(("2", "ab", 92), ("1", "b", 87))
        patches = {k: (k, edit(k, k)) for k in "ab"}
        selected, decisions, _ = tool["propose"](
            self.source, patches, *tool["evidence"]({"a": a, "b": b}), self.root)
        self.assertEqual(selected, ["b"])
        self.assertIn("inconsistent", decisions["a"])

    def test_raw_count_and_source_are_verified_before_reuse(self):
        traces, counts = self.root / "t", self.root / "m"
        trial = traces / "001"
        trial.mkdir(parents=True)
        base = fixtures["sample"]()
        control = {k: base[k] for k in ("lean", "instrument", "input", "source")}
        trace_record = dict(control=control, results=[dict(id="001")], totals=dict(fuel=1006))
        (traces / "summary.json").write_text(json.dumps(trace_record))
        patch = self.root / "edit.patch"
        patch.write_bytes(edit("a", "new"))
        with (self.root / "log").open("w") as log:
            fingerprint, digest = tool["meter"]["batch"]["apply_group"](self.source, trial, [patch], log)
        (self.source / "a").write_text("old\n")
        data = dict(base, settings={}, source=fingerprint, patch=digest)
        (trial / "trace.json").write_text(json.dumps(data))
        results = []
        for key, src, inst in [("control", "abc", 113), ("001", fingerprint, 99)]:
            p = counts / key
            p.mkdir(parents=True)
            results.append(dict(id=key, source=src, settings={}, fuel=1006, instructions=inst))
            (p / "count").write_text(f"summary: {inst}\n")
            (p / "stderr").write_text(f"I refs: {inst}\n")
            (p / "stdout").write_text(fixtures["PASS"] + "MEASURE\n" + fixtures["PASS"])
        report = dict(control=control, results=results)
        patches = {}
        records, _ = tool["collect"](traces, counts, self.source, patches, report)
        self.assertEqual(records["001"]["members"], (digest,))
        self.assertEqual(patches[digest][1], patch.read_bytes())
        replay = dict(report, control=dict(control, input="other"),
                      replay=dict(original=control, counts=[4, 1, 0, 0], fuel=1006))
        self.assertEqual(tool["collect"](traces, counts, self.source, {}, replay)[0], records)
        with self.assertRaisesRegex(ValueError, "controls differ"):
            tool["collect"](traces, counts, self.source, {}, dict(replay, control=dict(control, lean="other")))
        replay["replay"]["counts"][0] += 1
        with self.assertRaisesRegex(ValueError, "Checked"):
            tool["collect"](traces, counts, self.source, {}, replay)
        (self.source / "b").write_text("other\n")
        with self.assertRaisesRegex(ValueError, "source"):
            tool["collect"](traces, counts, self.source, {}, report)
        (counts / "001/count").write_text("summary: 31\n")
        with self.assertRaisesRegex(ValueError, "count"):
            tool["collect"](traces, counts, self.source, {}, report)

    def test_discover_uses_every_measured_identity_including_replays(self):
        def save(name, obj):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(obj))

        control = dict(input="old", source="base")
        first = dict(id="001", source="one", settings={})
        second = dict(id="002", source="two", settings={"mode": 1})
        report = dict(version="v", control=control, results=[dict(id="control"), first, second])
        save("m6/summary.json", report)
        save("other/replay/summary.json", dict(report, control=dict(control, input="new"),
                                               replay=dict(original=control)))
        for folder, row in (("t6", dict(second, source="other")), ("t8", dict(second, settings={})),
                            ("t10", second)):
            save(folder + "/summary.json", dict(control=control, totals={}, results=[first, second]))
            save(folder + "/001/trace.json", first)
            save(folder + "/002/trace.json", row)
        self.assertEqual(tool["discover"](self.root), [
            (self.root / "t10", self.root / folder) for folder in ("m6", "other/replay")])
        save("t6/002/trace.json", second)
        with self.assertRaisesRegex(ValueError, "2 matching"):
            tool["discover"](self.root)
        save("m6/summary.json", dict(report, results=[dict(first, source="absent")]))
        with self.assertRaisesRegex(ValueError, "0 matching"):
            tool["discover"](self.root)

    def test_discover_refuses_unusable_or_invalid_ids(self):
        with self.assertRaisesRegex(ValueError, "No measurements"):
            tool["discover"](self.root)
        for row in (dict(id="control"), dict(id="001", error="failed"), dict(id="../out")):
            report = dict(version="v", control={}, results=[row])
            (self.root / "summary.json").write_text(json.dumps(report))
            with self.assertRaisesRegex(ValueError, "No usable trial"):
                tool["discover"](self.root)

    def test_inventory_separates_inputs_and_keeps_ties_out_of_pairs(self):
        control = dict(input="old", source="base", lean="v")
        row = dict(id="001", source="candidate", settings={})
        trial = self.root / "t" / "001"
        trial.mkdir(parents=True)
        (trial / "trace.json").write_text(json.dumps(row))
        trace = dict(control=control, totals={}, results=[row])
        (trial.parent / "summary.json").write_text(json.dumps(trace))
        report = dict(control=control, results=[row], version="meter")
        for name, saved in [
            ("first", report), ("repeat", report),
            ("later", dict(report, control=dict(control, input="new"), replay=dict(original=control))),
            ("legacy", dict(report, replay=dict(path="old", input="old"))),
            ("missing", dict(report, results=[dict(row, source="other")])),
            ("failed", dict(report, results=[dict(row, error="build")]))
        ]:
            (self.root / name).mkdir()
            (self.root / name / "summary.json").write_text(json.dumps(saved))
        with patch.object(Path, "read_text", autospec=True, side_effect=Path.read_text) as reader:
            index = tool["inventory"](self.root)
            self.assertEqual(sum(c.args[0] == trial / "trace.json" for c in reader.call_args_list), 1)
        self.assertEqual({g["input"]: len(g["pairs"]) for g in index["groups"]}, {"old": 2, "new": 1})
        self.assertEqual([Path(r["counts"]).name for r in index["unresolved"]], ["failed", "legacy", "missing"])
        second = self.root / "duplicate"
        (second / "001").mkdir(parents=True)
        (second / "001/trace.json").write_text(json.dumps(row))
        (second / "summary.json").write_text(json.dumps(trace))
        tied = tool["inventory"](self.root)
        self.assertFalse(tied["groups"])
        self.assertEqual(sorted(len(r["matches"]) for r in tied["unresolved"]), [0, 0, 0, 2, 2, 2])


if __name__ == "__main__":
    unittest.main()
