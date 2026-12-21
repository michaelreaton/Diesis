"""Run with python3 -B scripts/test_profile_batch.py."""

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import runpy
import shutil
import struct
import tempfile
import unittest

tool = runpy.run_path(str(Path(__file__).with_name("profile-batch.py")))


class ProfileTests(unittest.TestCase):
    def test_call_costs_are_not_counted_twice_and_native_offsets_are_not_jit_addresses(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / "profile").write_text("""pid: 12
positions: instr line
events: Ir
summary: 0
ob=???
fn=???
0x100 0 42
calls=4 0x110 0
0x106 0 23
0x110 0 23
0x120 0 1
ob=/usr/lib/libc.so
fn=memcpy
0x100 0 15
totals: 81
""")
            (folder / "perf-12.map").write_text("0x100 10 Checker::Caller\n0x110 10 Checker::Callee\n")
            err = folder / "stderr"
            err.write_text("==12== I   refs: 81\n")
            self.assertEqual(tool["read_profile"](folder), {
                "Checker::Caller": 42, "Checker::Callee": 23, "[unmapped]": 1, "[native] libc.so memcpy": 15})
            err.write_text("==12== I   refs: 82\n")
            with self.assertRaisesRegex(ValueError, "disagree"):
                tool["read_profile"](folder)

    def test_calls_counts_entries_callers_and_equal_runs_without_call_costs(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / "profile").write_text("""pid: 7
positions: instr line
events: Ir
summary: 0
ob=???
fn=???
0x100 0 5
0x101 0 5
calls=5 0x120 0
0x103 0 900
0x105 0 2
calls=1 0x200 0
0x107 0 70
0x120 0 5
0x122 0 5
0x124 0 3
ob=/usr/lib/libc.so
fn=memset
0x10 0 4
totals: 29
""")
            (folder / "perf-7.map").write_text("0x100 10 Checker::Outer(int)\n0x120 10 Checker::Inner(int)\n")
            (folder / "stderr").write_text("I refs: 29\n")
            graph = tool["CallGraph"]()
            tool["read_profile"](folder, graph)
            cost, edges = graph.cost, graph.edges
            self.assertEqual(cost["Checker::Inner(int)"].total(), 13)
            self.assertEqual(cost["Checker::Outer(int)"].total(), 12)
            self.assertEqual(edges["Checker::Outer(int)", "Checker::Inner(int)"], 5)
            self.assertEqual(edges["Checker::Outer(int)", "[unmapped]"], 1)
            self.assertEqual(graph.inclusive["Checker::Outer(int)", "Checker::Inner(int)"], 900)
            self.assertEqual(graph.inclusive["Checker::Outer(int)", "[unmapped]"], 70)
            self.assertEqual(tool["runs"](cost["Checker::Inner(int)"]), [[0x120, 0x122, 5, 2], [0x124, 0x124, 3, 1]])
            out = io.StringIO()
            with redirect_stdout(out):
                tool["calls"](folder, "inner", 5)
            text = out.getvalue()
            self.assertIn("self 13 · entries 5 · 2.6 per entry", text)
            self.assertIn("caller             5  Checker::Outer", text)
            self.assertIn("    0x0-    0x2      2             5              10", text)
            with self.assertRaisesRegex(ValueError, "No profiled"):
                tool["calls"](folder, "missing", 5)

    def test_native_targets_and_duplicate_method_bodies(self):
        graph = tool["CallGraph"]()
        symbols = tool["ranges"](["100 10 M", "120 10 M"], graph)
        lines = ["ob=???", "fn=outer", "0x100 0 5", "cob=/lib/x.so", "cfn=native",
                 "calls=4 0x120 0", "0x101 0 99", "cfn=inner", "calls=1 0x120 0",
                 "0x102 0 42", "0x120 0 1", "totals: 6"]
        self.assertEqual(tool["exclusive"](lines, symbols, graph), {"M": 6})
        self.assertEqual(graph.bodies["M"], {(0x100, 0x110), (0x120, 0x130)})
        self.assertEqual(graph.edges["M", "[native] x.so native"], 4)
        self.assertEqual(graph.edges["M", "M"], 1)

    def test_overlap_and_truncation_are_visible(self):
        ranges = tool["ranges"](["100 10 A", "108 20 B"])
        lines = ["0xff 0 1", "0x100 0 10", "0x108 0 4", "0x110 0 7", "0x128 0 2"]
        with self.assertRaisesRegex(ValueError, "total"):
            tool["exclusive"](lines, ranges)
        self.assertEqual(tool["exclusive"](lines + ["totals: 24"], ranges),
                         {"A": 10, "[ambiguous JIT]": 4, "B": 7, "[unmapped]": 3})

    def test_added_and_removed_methods_reconcile_even_on_net_zero(self):
        result = tool["compare"]({"gone": 9, "f": 6}, {"new": 5, "f": 10})
        self.assertEqual((result["saved"], result["added"], result["delta"]), (9, 9, 0))
        self.assertEqual([row["delta"] for row in result["methods"]], [-9, 4, 5])

    def test_explanation_prices_call_volume_at_old_mean_and_preserves_remainders(self):
        split = tool["split_change"]
        r = split(100, 90, 10, 6)
        self.assertEqual((r["volume"], r["rate"]), (-40, 30))
        r = split(10, 20, 3, 4)
        self.assertEqual((r["volume"], r["rate"]), (3, 7))
        for counts in [(1, 0), (0, 1), (0, 0)]:
            r = split(9, 4, *counts)
            self.assertEqual((r["delta"], r["volume"], r["rate"]), (-5, None, None))
        for goal in (0, -1, 101, float("nan"), float("inf")):
            with self.assertRaisesRegex(ValueError, "percentage"):
                tool["budget"]([], 100, goal)
        self.assertEqual(tool["budget"]([{"after": 2}], 101, 1), (2, 2))

    def test_explain_shared_helpers_recursion_replay_and_overlap(self):
        # A hot method hands 60 instructions to a new helper. A caller into
        # the hot method costs 500 inclusive but the whole trial takes 110.
        main, helper = ("void [Diesis.Core] T::" + n + "()" for n in ("Main", "Helper"))
        native = "[native] lib.so Start"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def trial(name, cost, calls, extra):
                path = root / name
                path.mkdir()
                (path / "perf-3.map").write_text(f"100 10 {main}\n120 10 {helper}\n")
                (path / "Meter.deps.json").write_text("{}")
                (path / "Meter.runtimeconfig.json").write_text("{}")
                body = ("pid: 3\npositions: instr line\nevents: Ir\n"
                        f"ob=/lib.so\nfn=Start\n0x1 0 10\ncob=???\ncfn=???\ncalls={calls} 0x100 0\n"
                        f"0x4 0 500\nob=???\nfn=???\n0x100 0 {cost}\n")
                methods = {native: 10, main: cost}
                if extra:
                    body += "calls=2 0x120 0\n0x102 0 40\ncalls=1 0x120 0\n0x103 0 20\n0x120 0 60\n"
                    methods[helper] = 60
                total = sum(methods.values())
                (path / "profile").write_text(body + f"totals: {total}\n")
                (path / "stderr").write_text(f"I refs: {total}\n")
                identity = {"runner": tool["meter"]["runner_hash"](path), "source": name}
                return methods, identity

            base, baseline = trial("control", 150, 15, False)
            for name, cost, calls, extra in [("001", 100, 10, False), ("002", 40, 5, True)]:
                methods, identity = trial(name, cost, calls, extra)
                report = dict(tool["compare"](base, methods), control={"input": "abc"},
                              baseline=baseline, trial=identity)
                (root / name / "diff.json").write_text(json.dumps(report))
            current, previous = root / "002", root / "001"
            self.assertEqual(tool["explain"](current)["delta"], -50)
            result = tool["explain"](current, previous)
            self.assertEqual(result["delta"], 0)
            self.assertEqual(result["owners"]["[Diesis.Core] T"],
                             dict(before=100, after=100, saved=60, added=60, delta=0))
            edges = {e["callee"]: e for e in result["inclusive_edges"]}
            self.assertEqual(edges["[Diesis.Core] T::Main"]["after"], 500)
            self.assertEqual(edges["[Diesis.Core] T::Helper"]["new_calls"], 3)
            self.assertEqual(edges["[Diesis.Core] T::Helper"]["after"], 60)
            out = io.StringIO()
            with redirect_stdout(out):
                tool["show_explanation"](json.loads(json.dumps(result)), 3, ["T::", "Main"], 100)
            self.assertIn("Selected 2 methods · net +0 · remaining 100", out.getvalue())
            self.assertIn("short by 10", out.getvalue())
            self.assertIn("unpaired", out.getvalue())
            with self.assertRaisesRegex(ValueError, "No matching"):
                tool["show_explanation"](result, 3, ["Main", "typo"])
            with self.assertRaisesRegex(ValueError, "saved explanation"):
                tool["show_explanation"](report, 3)
            profile = current / "profile"
            profile.write_text(profile.read_text().replace("0x100 0 40", "0x100 0 39")
                               .replace("0x120 0 60", "0x120 0 61"))
            with self.assertRaisesRegex(ValueError, "Method counts"):
                tool["explain"](current)
            (current / "Meter.deps.json").write_text("changed")
            with self.assertRaisesRegex(ValueError, "Runner differs"):
                tool["explain"](current)

    def test_rebase_on_omission_requires_the_same_control_and_counts(self):
        def report(methods):
            return dict(tool["compare"]({"a": 10, "b": 3}, methods), control={"input": "x"}, baseline={})
        omission = report({"a": 8, "old": 4})
        full = report({"a": 5, "new": 6})
        result = tool["between"](omission, full)
        self.assertEqual((result["saved"], result["added"], result["delta"]), (7, 6, -1))
        for bad in (dict(full, control={"input": "y"}), dict(full, baseline={"runner": "other"}),
                    dict(full, after=12)):
            with self.assertRaises(ValueError):
                tool["between"](omission, bad)
        for row in full["methods"]:
            row["before"] = {"a": 3, "b": 10}.get(row["method"], 0)
        with self.assertRaisesRegex(ValueError, "control profile"):
            tool["between"](omission, full)

    def test_breakdown_preserves_stripped_offsets_and_uses_the_owner(self):
        before = {"[native] libcoreclr.so 0x426": 10, "void [Diesis.Core] A::B()": 18}
        after = {"[native] libcoreclr.so 0x650": 4, "void [System] A::B([Diesis.Core] X)": 20}
        diff = tool["compare"](before, after)
        self.assertEqual(diff["groups"]["Native libcoreclr.so"]["delta"], -6)
        self.assertEqual(diff["groups"]["Diesis"]["delta"], -18)
        self.assertEqual(diff["groups"]["Other managed code"]["delta"], 20)
        self.assertEqual(sum(g["delta"] for g in diff["groups"].values()), diff["delta"])

    def test_net_overloads_and_splits_preserves_totals_and_distinct_owners(self):
        old = "instance int32 [Diesis.Core] C::Check(int32)"
        new = "valuetype [System]X [Diesis.Core] C::Check(int64)"
        miss = "bool [Diesis.Core] C::Miss()"
        other = "void [Diesis.Core] D::Check()"
        native = "[native] a.so C::Check()"
        report = tool["compare"]({old: 150, other: 4, native: 10}, {new: 112, miss: 51, other: 2})
        grouped, = tool["families"]([report], [])
        self.assertEqual(grouped["saved"], 50)
        grouped, = tool["families"]([report], ["Check,Miss"])
        self.assertEqual(grouped["groups"], report["groups"])
        self.assertEqual({r["method"]: r["delta"] for r in grouped["methods"]},
                         {"[Diesis.Core] C::Check,Miss": 13, "[Diesis.Core] D::Check": -2, native: -10})
        for wrong in (["Check,Missing"], ["Miss,Check", "Check,More"], ["Check"]):
            with self.assertRaises(ValueError):
                tool["families"]([report], wrong)
        with self.assertRaisesRegex(ValueError, "totals"):
            tool["families"]([dict(report, after=999)], [])

    def test_grouped_recovery_joins_helpers_across_trials(self):
        main = "bool [Diesis.Core] C::Verify()"
        miss = "bool [Diesis.Core] C::VerifyMiss()"
        def report(methods):
            return dict(tool["compare"]({main: 10}, methods), control={}, baseline={})
        old, new = tool["families"]([report({main: 7}), report({main: 4, miss: 5})], ["Verify,VerifyMiss"])
        result = tool["recovery"](old, new)
        self.assertEqual((result["recovered"], result["remaining"], result["overall"]), (1, 2, 2))

    def test_recovery_caps_credit_and_exposes_savings_given_back(self):
        # From original -> shared control -> candidate, a reversal can
        # cross the original cost. Only the overlap counts as recovery.
        control = {"partial": 10, "overshoot": 8, "worse": 12, "lost": 2, "gone": 3}
        def report(methods):
            return dict(tool["compare"](control, methods), control={"input": "x"}, baseline={})
        old = report({"partial": 5, "overshoot": 6, "worse": 9, "lost": 9})
        trial = report({"partial": 7, "overshoot": 1, "worse": 15, "lost": 11, "new": 6})
        d = tool["recovery"](old, trial)
        self.assertEqual((d["recovered"], d["remaining"], d["given_back"]), (8, 5, 7))
        self.assertEqual((d["extra_saved"], d["extra_added"]), (5, 11))
        self.assertEqual(d["net"], -8 - 5 + 7 + 11)
        self.assertEqual(d["overall"], sum([7, 1, 15, 11, 6]) - sum([5, 6, 9, 9]))
        self.assertEqual(d["rows"][0]["method"], "partial")
        self.assertEqual(tool["recovery"](old, trial, "wOrSe")["net"], 3)
        with self.assertRaisesRegex(ValueError, "matching"):
            tool["recovery"](old, trial, "unknown")
        with self.assertRaisesRegex(ValueError, "control profile"):
            tool["recovery"](old, dict(trial, baseline={"runner": "another"}))


    def test_jitdump_checks_process_record_boundaries_and_missing_code(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            read = tool["jit_code"]
            with self.assertRaisesRegex(ValueError, "Missing"):
                read(folder, 12, set())
            file = folder / "jit-12.dump"
            header = struct.pack("<IIIIIIQQ", 0x4A695444, 1, 40, 62, 0, 12, 0, 0)
            stub = struct.pack("<IIQIIQQQQ", 0, 61, 0, 12, 12, 0, 123, 1024, 1) + b"stub\0"
            file.write_bytes(header + stub)
            self.assertEqual(read(folder, 12, set()), {})
            with self.assertRaisesRegex(ValueError, "truncated"):
                read(folder, 12, {(123, "stub")})
            for bad in (header[:16], header + stub[:-1], header + stub[:8],
                        header[:20] + struct.pack("<I", 13) + header[24:]):
                file.write_bytes(bad)
                with self.assertRaises(ValueError):
                    read(folder, 12, set())

    @unittest.skipUnless(shutil.which("objdump"), "needs objdump")
    def test_annotate_lists_exclusive_counts_and_calls_by_instruction(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            # push rbp; call +0; mov eax, 1; pop rbp; ret
            code = bytes([0x55, 0xE8, 0, 0, 0, 0, 0xB8, 1, 0, 0, 0, 0x5D, 0xC3])
            name = b"Checker::Hot(int)[Optimized]\0"
            body = struct.pack("<IIQQQQ", 12, 12, 0x1000, 0x1000, len(code), 1) + name + code
            record = struct.pack("<IIQ", 0, 16 + len(body), 0) + body
            header = struct.pack("<IIIIIIQQ", 0x4A695444, 1, 40, 62, 0, 12, 0, 0)
            (folder / "jit-12.dump").write_bytes(header + record)
            (folder / "perf-12.map").write_text("0x1000 d Checker::Hot(int)[Optimized]\n0x2000 8 Checker::Cold()\n")
            (folder / "profile").write_text("""pid: 12
positions: instr line
events: Ir
ob=???
fn=???
0x1000 0 7
0x1001 0 7
calls=7 0x2000 0
0x1001 0 70
0x1006 0 7
0x100b 0 7
0x100c 0 7
0x2000 0 70
totals: 105
""")
            (folder / "stderr").write_text("I refs: 105\n")
            out = io.StringIO()
            tool["annotate"](folder, "Hot", 0.0, out)
            text = out.getvalue()
            self.assertIn("35 instructions at 0x1000, size 0xd, entered 7 times · 5.0 per entry", text)
            self.assertRegex(text, r"7\s+1\s+call.*· calls 7× Cold")
            self.assertRegex(text, r"7\s+6\s+mov\s+eax,0x1")
            out = io.StringIO()
            tool["annotate"](folder, "Hot", 21, out)
            self.assertIn("35 elsewhere", out.getvalue())
            for bad in (-1, 101, float("nan")):
                with self.assertRaisesRegex(ValueError, "share"):
                    tool["annotate"](folder, "Hot", bad, out)
            profile = folder / "profile"
            saved = profile.read_text()
            profile.write_text(saved.replace("0x1006", "0x1007"))
            with self.assertRaisesRegex(ValueError, "Disassembly"):
                tool["annotate"](folder, "Hot", 0, out)
            profile.write_text(saved)
            (folder / "perf-12.map").write_text("0x1000 c Checker::Hot(int)[Optimized]\n")
            with self.assertRaisesRegex(ValueError, "disagree"):
                tool["annotate"](folder, "Hot", 0.0, io.StringIO())
            with self.assertRaisesRegex(ValueError, "No method"):
                tool["annotate"](folder, "Missing", 0.0, io.StringIO())

if __name__ == "__main__":
    unittest.main()
