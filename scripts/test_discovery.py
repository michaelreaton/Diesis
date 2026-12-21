"""Behavioral checks for the offline analysis and campaign tools."""

import copy
import hashlib
import json
from pathlib import Path
from unittest.mock import patch
import runpy
import tempfile
import unittest


def load(name):
    return runpy.run_path(str(Path(__file__).with_name(name + ".py")))


campaign = load("campaign")
costs = load("kernel-costs")
history = load("kernel-history")
probe = load("repeat-kernel")


class SearchTests(unittest.TestCase):
    def test_round_result_measures_goal_from_the_previous_source_only(self):
        progress = load("round-result")["progress"]
        rows = {"control": dict(source="older", instructions=200),
                "003": dict(source="last", settings={}, instructions=100),
                "002": dict(source="trial", settings={}, instructions=95)}
        self.assertEqual(progress(rows, "last", "002", 20),
                         "+5.0000% vs previous round · 25.00% of the 20% goal")
        rows["002"]["instructions"] = 105
        self.assertIn("-25.00% of", progress(rows, "last", "002", 20))
        for key in ("003", "control", "missing"):
            with self.assertRaises(ValueError):
                progress(rows, "last", key, 20)
        for goal in (0, float("nan"), -1, 101):
            with self.assertRaises(ValueError):
                progress(rows, "last", "002", goal)
        for key in ("002", "003"):
            with self.assertRaisesRegex(ValueError, "Replay"):
                progress({**rows, key: dict(rows[key], reused="old")}, "last", "002", 20)
        with self.assertRaisesRegex(ValueError, "previous-round"):
            progress(rows, "wrong", "002", 20)

    def test_file_diagnosis_keeps_unmeasured_effects_unknown(self):
        items = ("a.diff", "b.diff", "c.diff")
        groups = dict(zip("1234", campaign["omissions"](items), strict=True))
        self.assertEqual(groups, {"1": items, "2": items[1:], "3": ("a.diff", "c.diff"), "4": items[:2]})
        parts = {name: dict(file=name[0]) for name in items}
        rows = {key: dict(instructions=n, fuel=100) for key, n in zip("0123", [120, 90, 80, 97])}
        rows["2"]["reused"] = "earlier"
        diagnosis = campaign["diagnose"](rows, groups, "0", parts, {"4": "no runner"})
        a, b, c = diagnosis["files"]
        self.assertEqual((a["status"], a["saved"], a["reused"]), ("hurts", -10, True))
        self.assertEqual((b["status"], b["saved"]), ("helps", 7))
        self.assertEqual((c["status"], c["failures"]), ("unknown", {"4": "no runner"}))
        self.assertNotIn("saved", c)
        del rows["1"]
        failed = campaign["diagnose"](rows, groups, "0", parts, {"1": "failed", "4": "missing"})
        self.assertTrue(all(r["status"] == "unknown" for r in failed["files"]))
        single = dict(zip("2", campaign["omissions"](items[:1]), strict=True))
        result = campaign["diagnose"](rows, single, "0", parts, {})
        self.assertEqual(result["files"][0]["saved"], 40)

    def test_winner_export_uses_one_measured_subset_and_verifies_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            a, b = (out / name for name in ("a", "b"))
            a.write_bytes(b"first")
            b.write_bytes(b"second")
            plan = dict(patches={str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in [a, b]})
            winner = dict(id="2", members=(str(b),), source="hash", saved=8)
            export = campaign["export_winner"]
            self.assertIsNone(export(out, [dict(winner, saved=-1)], plan))
            self.assertFalse((out / "best.diff").exists())
            b.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "changed"):
                export(out, [winner], plan)
            b.write_bytes(b"second")
            self.assertEqual(export(out, [winner], plan)["source"], "hash")
            self.assertEqual((out / "best.diff").read_bytes(), b"second")

    def test_edit_diagnosis_attributes_each_standalone_omission_independently(self):
        groups = {"2": ("full",), "3": ("omit1",), "4": ("omit2",)}
        edits = {"omit1": {"file": "A -1,1 +1,1"}, "omit2": {"file": "A -2,1 +2,1"}}
        rows = {"2": dict(instructions=90, fuel=10), "3": dict(instructions=80, fuel=12)}
        a, b = campaign["diagnose"](rows, groups, "1", edits, {"4": "build"}, True)["edits"]
        self.assertEqual((a["file"], a["saved"], a["fuel_delta"]), ("A -1,1 +1,1", -10, -2))
        self.assertEqual((b["status"], b["failures"]), ("unknown", {"4": "build"}))

    def test_transfer_matches_the_build_and_reference_even_when_slots_move(self):
        base = dict(input="long", source="root", lean="4.38", instrument="hooks",
                    binary="frozen", counts=[4, 1, 0, 0], fuel=1006)
        def row(key, src, n):
            return dict(id=key, source=src, settings={}, binary=src, runner=src, probe="probe",
                        fuel=1006, instructions=n)
        control = row("control", "root", 200)
        screen = {"control": control, "001": row("001", "ref", 100), "002": row("002", "test", 95)}
        groups = {"002": ("idea",)}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            report = load("test_trace_kernel")["PASS"]
            for key in ("control", "009", "001"):
                (root / key).mkdir()
                (root / key / "stdout").write_text(report + "MEASURE\n" + report)
            def audit(ref=None, **changes):
                rows = [control, ref or row("009", "ref", 100), dict(row("001", "test", 103), **changes)]
                data = dict(control=base, results=rows, version="v")
                with patch.dict(campaign["transfer"].__globals__,
                                checked=lambda _: (data, {r["id"]: r for r in rows})):
                    return campaign["transfer"](root, base, "v", screen, groups, "001")
            result, = audit()["ranking"]
            self.assertEqual((result["archive_id"], result["id"]), ("001", "002"))
            self.assertTrue(result["reversed"])
            self.assertEqual(result["shift_pp"], -8)
            for change in [dict(runner="other"), dict(probe="other"), dict(binary="other"),
                           dict(settings={"RUN_TERMS": 4}), dict(reused="copy")]:
                self.assertIn("002", audit(**change)["missing"])
            self.assertEqual(audit(ref=dict(row("009", "ref", 100), reused="copy"))["ranking"], [])
            with self.assertRaisesRegex(ValueError, "fuel"):
                audit(fuel=123)
            (root / "009/stdout").write_text(report + "MEASURE\n" + report.replace("accepted", "rejected"))
            with self.assertRaisesRegex(ValueError, "accept"):
                audit()

    def test_runtime_grid_and_patch_depth(self):
        knobs = ["A=0", "A=1", "B=3"]
        self.assertEqual(list(campaign["design"](knobs, 3, True)),
                         [(knobs[0],), (knobs[1],), (knobs[2],), (knobs[0], knobs[2]), (knobs[1], knobs[2])])
        self.assertEqual(len(list(campaign["design"](knobs, 2, False))), 6)
        with self.assertRaises(ValueError):
            list(campaign["design"](["A", "A"], 1, False))

    def test_two_losers_can_win_together_and_incomplete_groups_still_rank(self):
        rows = {k: dict(instructions=n, fuel=5, source=k, settings={}) for k, n in
                zip("abcde", [200, 212, 208, 172, 191])}
        rows["a"]["reused"] = "old"
        groups = {"b": ("X",), "c": ("Y",), "d": ("X", "Y"), "e": ("X", "Z"), "f": ("Z",)}
        best, next_best, *rest = campaign["rank"](rows, groups, "a")
        self.assertEqual((best["saved"], best["extra"], best["beyond_best"]), (28, 48, 36))
        self.assertTrue(best["reused"])
        self.assertEqual(best["marginal"], {"X": 36, "Y": 40})
        self.assertNotIn("extra", next_best)
        self.assertEqual(len(rest), 2)

    def test_raw_counts_and_hashes_must_agree_with_trial(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            row = dict(id="001", instructions=50, runner="a", probe="b")
            path = folder / "summary.json"
            path.write_text(json.dumps(dict(results=[row])))
            with patch.dict(campaign["meter"], count=lambda _: 50, runner_hash=lambda _: "a", probe_hash=lambda _: "b"):
                self.assertEqual(campaign["checked"](folder)[1]["001"], row)
                for field in ["instructions", "runner", "probe"]:
                    path.write_text(json.dumps(dict(results=[dict(row, **{field: 0})])))
                    with self.assertRaises(ValueError):
                        campaign["checked"](folder)
                path.write_text(json.dumps(dict(results=[dict(row, error="failed"), row])))
                with self.assertRaises(ValueError):
                    campaign["checked"](folder)

    def test_confidence_does_not_stop_on_apparent_success(self):
        run = campaign["confidence"]
        self.assertEqual(run([2]*6, 7, 0)["status"], "continue")
        self.assertEqual(run([2]*6, 6, 0)["best_possible_p"], 0.03125)
        self.assertEqual(run([-2]*6, 6, 0)["status"], "regression")
        self.assertEqual(run([1, -1], 6, 0)["status"], "futile")
        self.assertEqual(run([1, 1], 2, 0)["status"], "inconclusive")
        self.assertEqual(run([.1]*6, 6, .1)["wins"], 0)
        self.assertEqual(run([1, 2, 20], 3, 0)["mad_pct"], 1)
        with self.assertRaises(ValueError):
            run([], 5, 0)

    def test_campaign_recomputes_both_comparisons_for_archived_and_unmatched_trials(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            rows = [dict(id=k, instructions=n, runner="a", probe="b", settings={}, fuel=5, source=k)
                    for k, n in [("001", 33_000_000_000), ("002", 32_000_923_747)]]
            rows[1]["projection"] = {"estimated_mathlib": 1}
            sample = "133fc2c8aaf7f201b59a81a637eb634a6b897b5888011ea0de7dcf9fff83842f"
            counts = {r["id"]: r["instructions"] for r in rows}

            def replay(digest):
                data = dict(control=dict(input=digest, lean="4.38.0-rc1"), results=rows, version="valgrind-3.26.0")
                (folder / "summary.json").write_text(json.dumps(data))
                with patch.dict(campaign["meter"], count=lambda p: counts[p.name],
                                runner_hash=lambda _: "a", probe_hash=lambda _: "b"):
                    _, verified = campaign["checked"](folder)
                return campaign["rank"](verified, {"002": ("trial",)}, "001")[0]

            matched = replay(sample)
            self.assertEqual(matched["projection"]["estimated_mathlib"], 366_167_457_628)
            self.assertAlmostEqual(matched["saved_pct"], 3.0275, places=4)
            self.assertIn("+34.096% on prefix vs 1.1.0", campaign["comparison"](matched))
            self.assertIn("+28.069% vs 1.1.0 on Mathlib", campaign["comparison"](matched))
            self.assertIn("31.782% to hypothetical first", campaign["comparison"](matched))
            unmatched = replay("other")
            self.assertNotIn("projection", unmatched)
            self.assertIn("unavailable", campaign["comparison"](unmatched))


class CostTests(unittest.TestCase):
    def test_instruction_classes(self):
        op = costs["classify"]
        self.assertEqual(op("mov    QWORD PTR [rsp+0x8],rax", "xor    rax,rax"), "frame-zero")
        self.assertEqual(op("mov    QWORD PTR [rsp+0x8],rax", ""), "stack-store")
        self.assertEqual(op("mov    eax,DWORD PTR [rbp-0x10]", ""), "stack-access")
        self.assertEqual(op("lea    rax,[rbp+0x18]", ""), "address")
        self.assertEqual(op("jae    0x81", ""), "branch")
        self.assertEqual(op("rep movs BYTE PTR es:[rdi],BYTE PTR ds:[rsi]", ""), "copy")

    def test_model_charges_overhead_and_refuses_overlap(self):
        report = dict(total=200, bodies={"A": [dict(entries=3)]}, operations={"A": {"call": 40, "other": 60}})
        scenario = costs["scenario"]
        result = scenario(report, ["A,call,50,50,1", "A,other,0,50,1"])
        self.assertEqual(result["net_pct"], 2)
        self.assertEqual(result["maximum"], 100)
        self.assertEqual(result["scenarios"][0]["break_even_hit_pct"], 15)
        for extra in ["A,*,50,50,0", "B,*,50,50,0", "A,other,nan,5,0"]:
            with self.assertRaises(ValueError):
                scenario(report, ["A,call,50,50,1", extra])

    def test_identical_layout_reports_cost_movement_with_no_net_delta(self):
        def body(key, a, b):
            return dict(listing=key, instructions=[dict(offset=i, op="branch", asm="jne", cost=n)
                                                   for i, n in enumerate((a, b)) if n])
        a = dict(bodies={"A": [body("x", 10, 0)], "B": [body("y", 1, 0)]})
        b = dict(bodies={"A": [body("x", 5, 5)], "B": [body("z", 2, 0)]})
        self.assertEqual([r["delta"] for r in costs["aligned"](a, b)], [-5, 5])
        b["bodies"]["A"].append(body("x", 0, 5))
        self.assertFalse(costs["aligned"](a, b))

    def test_shifted_branch_and_runtime_reconcile(self):
        def view(n, offset, other):
            return dict(total=n+other, methods={"A": n, "runtime": other},
                        operations={"A": {"branch": n}, "runtime": {"unclassified": other}},
                        bodies={"A": [dict(instructions=[dict(cost=n, op="branch", offset=offset)])]})
        a, b = view(40, 10, 5), view(20, 17, 10)
        changes = costs["fingerprint"](a, b)
        self.assertEqual([r["delta"] for r in changes], [-20, 5])
        self.assertEqual(changes[0]["after_sites"], [(20, 0, 17)])
        b["total"] += 1
        with self.assertRaises(ValueError):
            costs["fingerprint"](a, b)


class EvidenceTests(unittest.TestCase):
    def test_repeats_separate_equal_ids_from_other_operands(self):
        text = ("ARGUMENTS 10 5 3 2\nREPEAT Eval.App X>Eval 4 2 0 0 0\n"
                "REPEAT MkApp1 X>Eval 7 3 2 1 1")
        data = dict(uses={}, created=1, edge={"X>Eval": {"calls": 4}})
        result = probe["summarize"](text, data)
        self.assertEqual(result["totals"]["MkApp1"]["different_id"], 1)
        for bad in [text.replace("10 5", "3 5"), text.replace("7 3", "7 4"), text.replace("4 2", "5 2"), text + "\n" + text]:
            with self.assertRaises(ValueError):
                probe["summarize"](bad, data)

    def test_matches_paired_events_and_catches_bad_ratio_or_partial_ledger(self):
        text = "detail late theorems 42 fuel 17 traverse 20\n"
        text += "".join(f"{k} 20 4 5.0\n" for k in history["EVENTS"])
        rows = list(history["gaps"](history["paired"](text)))
        self.assertEqual(rows[-1]["excess"], 16)
        self.assertEqual(rows[-1]["operation"], "delta requests")
        for bad in [text.replace("5.0", "4.9"), text.rsplit("27 ", 1)[0], text+text]:
            with self.assertRaises(ValueError):
                history["paired"](bad)

    def test_same_number_of_declarations_is_not_a_match(self):
        a = dict(input="0"*64, scopes={"all": dict(declarations=2, population="1"*64, events={"app": 10})})
        b = copy.deepcopy(a)
        b["scopes"]["all"]["events"]["app"] = 0
        self.assertIsNone(next(history["gaps"](history["compare"](a, b)))["ratio"])
        b["scopes"]["all"]["population"] = "2"*64
        with self.assertRaises(ValueError):
            history["compare"](a, b)

    def test_changed_line_search_ignores_location_and_matches_direction(self):
        a = b"--- a/src/F\n+++ b/src/F\n@@ -1 +1 @@\n-x\n+y\n"
        b = a.replace(b"1", b"4")
        self.assertEqual(history["edits"](a), history["edits"](b))
        self.assertFalse(history["edits"](a) & history["edits"](b.replace(b"F", b"G")))
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "1").mkdir()
            (d / "1/test.diff").write_bytes(a)
            ledger = d / "ledger"
            ledger.write_text("search,trial,baseline,input,cpu_pct,use\n1,test,abc,s,2,screen\n"
                              "1,test,xyz,s,-1,screen\n1,missing,abc,s,0,screen\n")
            r = history["history"]([], b, None, ledger, d)
            self.assertEqual((r["distinct"], r["missing"]), (1, 1))
            self.assertFalse(r["results"][0]["exact"])
            self.assertTrue(r["results"][0]["sign_change"])
            self.assertEqual(r["results"][0]["similarity"], 1)

    def test_changed_archived_patch_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "001").mkdir()
            digest = hashlib.sha256(b"abc").hexdigest()
            (d / "001/members.json").write_text(json.dumps([dict(size=3, sha256=digest)]))
            (d / "001/idea.diff").write_bytes(b"abc")
            plan = dict(inputs={"B": dict(traces=tmp, control=dict(input="abc"))},
                        names={digest: "a"}, batches={"B": {"001": dict(instructions=90),
                        "control": dict(instructions=100, source="b")}}, effects={digest: [
                            dict(batch="B", trial="001", without="control", change=-.1, delta=-10, losing=False)]})
            (d / "plan").write_text(json.dumps(plan))
            def run():
                return history["history"]([d / "plan"], b"abc", None)
            self.assertTrue(run()["results"][0]["exact"])
            # A rebased control keeps its original trial id under the control key.
            plan["batches"]["B"]["control"]["id"] = "002"
            plan["effects"][digest][0]["without"] = "002"
            (d / "plan").write_text(json.dumps(plan))
            self.assertEqual(run()["results"][0]["observations"][0]["source"], "b")
            (d / "001/idea.diff").write_bytes(b"bad")
            with self.assertRaises(ValueError):
                run()


if __name__ == "__main__":
    unittest.main()
