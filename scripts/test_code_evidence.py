"""Run with python3 -B scripts/test_code_evidence.py. No compiler or checker needed."""

import contextlib
import io
import json
from pathlib import Path
import runpy
import struct
import tempfile
import unittest

tool = runpy.run_path(str(Path(__file__).with_name("code-evidence.py")))
code = tool["code"]
meter = runpy.run_path(str(Path(__file__).with_name("measure-batch.py")))
PASS = runpy.run_path(str(Path(__file__).with_name("test_measure_batch.py")))["PASS"]


def assembly(methods, *, flag=0x16, native=0, literal="text"):
    """Assemble a small PE file with one class. Bodies may call methods by name."""
    strings, blobs, us = bytearray(b"\0"), bytearray(b"\0"), bytearray(b"\0")

    def text(s):
        strings.extend(s.encode() + b"\0")
        return len(strings) - len(s) - 1

    def blob(b):
        blobs.extend(bytes([len(b)]) + b)
        return len(blobs) - len(b) - 1

    raw = literal.encode("utf-16le") + b"\0"
    us.extend(bytes([len(raw)]) + raw)
    order = {name: i + 1 for i, name in enumerate(methods)}
    base, bodies, starts = 0x2000, bytearray(72), []
    for body in methods.values():
        il = b"".join(b"\x28" + struct.pack("<I", 0x06000000 | order[op]) if isinstance(op, str)
                      else op for op in body)
        starts.append(base + len(bodies))
        bodies.extend(bytes([len(il) << 2 | 2]) + il)
    signature = blob(b"\0\0\x01")
    counts = {0: 1, 2: 2, 6: len(methods)}
    rows = struct.pack("<HHHHH", 0, text("m"), 1, 0, 0)
    rows += struct.pack("<IHHHHH", 0, text("<Module>"), 0, 0, 1, 1)
    rows += struct.pack("<IHHHHH", 1, text("Kernel"), text("Test"), 0, 1, 1)
    for name, rva in zip(methods, starts):
        rows += struct.pack("<IHHHHH", rva, 0, flag, text(name), signature, 1)
    tables = struct.pack("<IBBBBQQ", 0, 2, 0, 0, 1, sum(1 << t for t in counts), 0)
    tables += struct.pack(f"<{len(counts)}I", *counts.values()) + rows
    heaps = [(b"#~", tables), (b"#Strings", bytes(strings)), (b"#US", bytes(us)),
             (b"#GUID", bytes(16)), (b"#Blob", bytes(blobs))]
    heaps = [(n, d + bytes(-len(d) % 4)) for n, d in heaps]
    names = [n + bytes(4 - len(n) % 4) for n, _ in heaps]
    at = 20 + 4 + sum(8 + len(n) for n in names)
    root = struct.pack("<IHHII4sHH", 0x424A5342, 1, 1, 0, 4, b"v4\0\0", 0, len(heaps))
    for name, (_, data) in zip(names, heaps):
        root += struct.pack("<II", at, len(data)) + name
        at += len(data)
    root += b"".join(d for _, d in heaps)
    while len(bodies) % 4:
        bodies.append(0)
    struct.pack_into("<IHHII", bodies, 0, 72, 2, 5, base + len(bodies), len(root))
    struct.pack_into("<II", bodies, 64, native, native)
    section = bytes(bodies) + root
    head = bytearray(0x200)
    head[:2] = b"MZ"
    struct.pack_into("<I", head, 0x3C, 0x80)
    head[0x80:0x84] = b"PE\0\0"
    struct.pack_into("<HH12xHH", head, 0x84, 0x14C, 1, 224, 0x2102)
    struct.pack_into("<H", head, 0x98, 0x10B)
    struct.pack_into("<II", head, 0x98 + 96 + 14 * 8, base, 72)
    struct.pack_into("<8sIIII", head, 0x98 + 224, b".text", len(section), base, len(section), 0x200)
    return bytes(head) + section


RET, NOP, LDSTR = b"\x2a", b"\0", b"\x72\x01\0\0\x70\x26"
# Methods A and B vary independently. C calls both, so its tokens move with them.
BASE = dict(A=[RET], B=[RET], C=["A", "B", RET])


def build(a=0, b=0, extra=0, **options):
    methods = dict(BASE, A=[NOP] * a + [RET], B=[NOP] * b + [RET])
    if extra:
        methods = {"New": [NOP] * (extra - 1) + [RET], **methods}
    return assembly(methods, **options)


class CodeTests(unittest.TestCase):
    def changed(self, left, right):
        a, b = code["fingerprint"](left), code["fingerprint"](right)
        return {k.split("::")[-1].split("(")[0] for k in a.keys() | b.keys() if a.get(k) != b.get(k)}

    def test_moved_tokens_are_the_same_code(self):
        # Adding a method first renumbers every call target after it.
        self.assertNotEqual(build(), build(extra=1))
        self.assertEqual(self.changed(build(), build(extra=1)), {"New"})

    def test_reports_only_edited_methods(self):
        self.assertEqual(self.changed(build(), build(a=1)), {"A"})
        self.assertEqual(self.changed(build(), build(a=1, b=2)), {"A", "B"})

    def test_call_target_literal_and_flags_count(self):
        swapped = assembly(dict(BASE, C=["B", "A", RET]))
        self.assertEqual(self.changed(build(), swapped), {"C"})
        one = [assembly(dict(BASE, A=[LDSTR, RET]), literal=s) for s in ("text", "next")]
        self.assertEqual(self.changed(*one), {"A"})
        self.assertEqual(self.changed(build(), build(flag=0x13)), {"A", "B", "C"})

    def test_nullability_annotations_are_not_code(self):
        from unittest.mock import patch
        module = code["Assembly"]
        data = build()
        real = module.tables

        def annotated(names):
            def tables(self):
                real(self)
                # Annotate method A with a made-up reference to each attribute.
                self.rows[12] = [[(6, 1), (10, i), 0] for i, _ in enumerate(names, 1)]
            token = module.token
            return patch.multiple(module, tables=tables, token=lambda self, t, i: names[i - 1] + "::.ctor()"
                                  if t == 10 else token(self, t, i))

        prefix = "[System.Runtime]System.Runtime.CompilerServices."
        plain, old = code["fingerprint"](data), code["fingerprint"](data, 1)
        self.assertEqual(plain, old)
        with annotated([prefix + "NullableContextAttribute", prefix + "NullableAttribute"]):
            self.assertEqual(code["fingerprint"](data), plain)
            self.assertNotEqual(code["fingerprint"](data, 1), plain)
        with annotated([prefix + "SkipLocalsInitAttribute"]):
            self.assertNotEqual(code["fingerprint"](data), plain)

    def test_rejects_code_it_cannot_compare(self):
        with self.assertRaisesRegex(ValueError, "Precompiled"):
            code["fingerprint"](build(native=16))
        with self.assertRaisesRegex(ValueError, "Unknown opcode"):
            code["fingerprint"](assembly(dict(BASE, A=[b"\x24", RET])))
        with self.assertRaises(ValueError):
            code["fingerprint"](b"MZ" + bytes(200))

    def test_closure_ordinals_ignore_unrelated_members(self):
        pattern = code["ORDINAL"]
        for name, found in (("<>c__DisplayClass12_0", ["12"]), ("<Run>b__7_1", ["7"]),
                            ("<Run>g__Local|31_2", ["31"]), ("<>9__4", ["4"])):
            self.assertEqual(pattern.findall(name), found)


class Archive(unittest.TestCase):
    """Writes small measurement archives."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.clock = 1_000_000

    def trial(self, batch, key, dll, count, fuel=1006, **extra):
        """Write one trial in the layout produced by measure-batch.py."""
        import os
        folder = self.root / batch / key
        folder.mkdir(parents=True)
        (folder / "Diesis.Core.dll").write_bytes(dll)
        (folder / "Meter.dll").write_bytes(extra.pop("driver", build()))
        for name in ("Meter.deps.json", "libmeterprobe.so"):
            (folder / name).write_text("fixed")
        config = dict(runtimeOptions=dict(configProperties=extra.pop("config", {"System.GC.Server": True})))
        (folder / "Meter.runtimeconfig.json").write_text(json.dumps(config))
        text = PASS.replace("1,006", f"{fuel:,}")
        (folder / "stdout").write_text(text + "\nMEASURE\n" + text)
        self.clock += 60
        (folder / "count").write_text(f"summary: {count}\n")
        (folder / "stderr").write_text(f"=={self.clock}== I refs: {count:,}\n")
        os.utime(folder / "count", (self.clock, self.clock))
        row = dict(id=key, label=key, source=extra.pop("source", batch + key), settings={}, fuel=fuel,
                   instructions=count, runner=meter["runner_hash"](folder), probe=meter["probe_hash"](folder))
        row.update(extra)
        path = self.root / batch / "summary.json"
        report = json.loads(path.read_text()) if path.exists() else dict(
            control=dict(input="i" * 64, lean="4.38"), version="valgrind-3.26.0", results=[])
        report["results"].append(row)
        path.write_text(json.dumps(report))
        return folder

    def index(self):
        index = tool["empty"]()
        tool["update"](index, [self.root], jobs=1, meter=meter)
        tool["calibrate"](index)
        return index

    def square(self):
        self.base = self.trial("one", "001", build(), 1000)
        self.a = self.trial("one", "002", build(a=1), 900)
        self.b = self.trial("one", "003", build(b=1), 950)


class EvidenceTests(Archive):
    def test_matching_il_from_another_source_groups_runs(self):
        self.square()
        again = self.trial("two", "001", build(a=1), 902, source="renamed")
        index = self.index()
        result = tool["show"](index, again, self.a, [], [])
        self.assertEqual(result["members"], [])
        self.assertEqual(result["answers"][0]["measured"]["readings"], 2)
        self.assertEqual(tool["audit"](index)[0]["repeated_from_new_source"], 1)

    def test_live_slot_cannot_borrow_an_older_measurement(self):
        self.square()
        index = self.index()
        (self.a / "Diesis.Core.dll").write_bytes(build(a=3))
        with self.assertRaisesRegex(ValueError, "changed since indexing"):
            tool["resolve"](index, self.a)
        (self.b / "libmeterprobe.so").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "changed since indexing"):
            tool["resolve"](index, self.b)

    def test_changed_runtime_settings_in_an_indexed_slot(self):
        self.square()
        index = self.index()
        path = self.root / "one/summary.json"
        report = json.loads(path.read_text())
        report["results"][0]["settings"]["DOTNET_TieredPGO"] = "1"
        path.write_text(json.dumps(report))
        with self.assertRaisesRegex(ValueError, "changed since indexing"):
            tool["resolve"](index, self.base)

    def test_prices_an_unmeasured_combination(self):
        self.square()
        index = self.index()
        answer = tool["show"](index, self.b, None, [(str(self.a), str(self.base))], [])["answers"][0]
        self.assertAlmostEqual(answer["forecast"]["change"], -10)
        self.assertEqual(answer["forecast"]["predicted"], 855)
        # Three measurements cannot support an error band.
        self.assertIsNone(answer["forecast"]["limit"])
        self.assertNotIn("measured", answer)

    def test_reads_a_published_build_without_trusting_any_count_in_it(self):
        self.square()
        index = self.index()
        out = self.root / "out"
        out.mkdir()
        (out / "Diesis.Core.dll").write_bytes(build(a=1, b=1))
        config = dict(runtimeOptions=dict(configProperties={"System.GC.Server": True}))
        (out / "diesis.runtimeconfig.json").write_text(json.dumps(config))
        (out / "count").write_text("summary: 1\n")
        answer = tool["show"](index, out, self.base, [], [])["answers"][0]
        self.assertNotIn("measured", answer)
        self.assertEqual(answer["forecast"]["predicted"], 855)
        self.assertAlmostEqual(answer["change"], -14.5)
        self.assertEqual(len(self.index()["readings"]), 3)

    def test_backtest_never_uses_later_readings(self):
        self.square()
        self.trial("one", "004", build(a=1, b=1), 860)
        # A later repeat would change the median of the background.
        self.trial("late", "001", build(), 2000)
        cohort = tool["cohorts"](self.index())[0]
        (check,) = cohort.backtest()
        self.assertTrue(check["path"].endswith("004"))
        self.assertAlmostEqual(check["error"], 100 * (855 / 860 - 1))
        expected = 100 * abs(1 / (1 + check["actual"] / 100) - 1)
        self.assertAlmostEqual(tool["audit"](self.index())[0]["unchanged_quantiles"][0], expected)

    def test_hidden_measurements_do_not_influence_calibration(self):
        self.square()
        self.trial("one", "004", build(a=1, b=1), 860)
        index = self.index()
        self.assertEqual(tool["audit"](index)[0]["predictions"], 1)
        for slot in (self.base, self.a, self.b):
            hidden = [str(slot)]
            self.assertEqual(tool["audit"](index, hidden)[0]["predictions"], 0)
            cohort = tool["cohorts"](index, hidden)[0]
            self.assertEqual(tool["band"](index, cohort, hidden), (None, 0))

    def test_timestamp_ties_are_not_prior_observations(self):
        self.square()
        self.trial("one", "004", build(a=1, b=1), 860)
        index = self.index()
        for row in index["readings"]:
            row["when"] = 42
        self.assertEqual(tool["cohorts"](index)[0].backtest(), [])

    def test_pair_lookup_checks_bits_after_a_tag_collision(self):
        from unittest.mock import patch
        self.square()
        self.trial("one", "004", build(a=1, b=1), 860)
        self.trial("one", "005", build(a=2, b=2), 760)
        cohort = tool["cohorts"](self.index())[0]
        expected = cohort.backtest()
        self.assertEqual(len(expected), 1)
        with patch("zlib.crc32", return_value=0):
            self.assertEqual(cohort.backtest(), expected)

    def test_conflicting_only_cohort_cannot_supply_a_price(self):
        slot = self.trial("one", "001", build(), 1000)
        self.trial("one", "002", build(), 1050, fuel=1500)
        result = tool["show"](self.index(), slot, None, [], [])
        self.assertEqual(result["answers"], [])

    def test_bad_assembly_can_be_repaired_and_reindexed(self):
        self.trial("one", "001", b"MZ", 1000)
        index = self.index()
        self.assertEqual(len(index["rejected"]), 1)
        self.assertEqual(index["readings"], [])
        (self.root / "one/summary.json").unlink()
        import shutil
        shutil.rmtree(self.root / "one/001")
        self.trial("one", "001", build(), 1000)
        self.assertEqual(tool["update"](index, [self.root], jobs=1, meter=meter), (1, 1))
        self.assertEqual(index["rejected"], [])

    def test_edits_that_touch_the_same_method_do_not_stack(self):
        self.square()
        other = self.trial("one", "004", build(a=2), 800)
        answer = tool["show"](self.index(), self.a, None, [(str(other), str(self.base))], [])["answers"][0]
        self.assertTrue(answer["forecast"]["steps"][0]["clash"])
        self.assertIsNone(answer["forecast"]["change"])

    def test_two_versions_of_an_added_method_do_not_stack(self):
        self.square()
        first = self.trial("one", "004", build(extra=1), 800)
        second = self.trial("one", "005", build(a=1, extra=2), 700)
        answer = tool["show"](self.index(), second, None, [(str(first), str(self.base))], [])["answers"][0]
        self.assertIn("New", answer["forecast"]["steps"][0]["clash"][0])
        self.assertIsNone(answer["forecast"]["change"])

    def test_rejects_bad_evidence_and_copies(self):
        self.square()
        moved = self.trial("bad", "001", build(a=3), 700)
        (moved / "Diesis.Core.dll").write_bytes(build(a=4))
        wrong = self.trial("bad", "002", build(a=5), 700)
        (wrong / "count").write_text("summary: 600\n")
        failed = self.trial("bad", "003", build(a=6), 700)
        (failed / "stdout").write_text((failed / "stdout").read_text().replace("accepted:", "rejected:"))
        cached = self.trial("bad", "004", build(a=7), 700, reused="elsewhere")
        copy = self.trial("copy", "001", build(a=1), 900)
        for name in ("stderr", "count"):
            (copy / name).write_bytes((self.a / name).read_bytes())
        index = self.index()
        self.assertEqual(len(index["readings"]), 3)
        reasons = {Path(r["path"]).parent.name + Path(r["path"]).name: r["reason"] for r in index["rejected"]}
        self.assertEqual(set(reasons), {"bad001", "bad002", "bad003", "copy001"})
        self.assertIn("copy", reasons["copy001"])
        self.assertTrue(cached.exists())

    def test_withholds_equal_code_with_different_fuel(self):
        self.square()
        self.trial("two", "001", build(a=1), 900, fuel=2000)
        cohort = tool["cohorts"](self.index())[0]
        self.assertEqual(len(cohort.conflicts), 1)
        self.assertEqual(len(cohort.programs), 2)

    def test_separates_inputs_and_runtime_options(self):
        self.square()
        other = self.trial("long", "001", build(), 5000)
        path = self.root / "long/summary.json"
        report = json.loads(path.read_text())
        report["control"]["input"] = "j" * 64
        path.write_text(json.dumps(report))
        gc = self.trial("one", "004", build(), 990, config={"System.GC.Server": False})
        index = self.index()
        self.assertEqual(sorted(len(c.programs) for c in tool["cohorts"](index)), [1, 4])
        result = tool["show"](index, gc, self.base, [], [])
        self.assertEqual([m[1] for m in result["members"]], ["option System.GC.Server"])
        self.assertTrue(other.exists())

    def test_driver_rebuild_compares_but_changed_driver_does_not(self):
        self.square()
        # Unused literal heap data differs, as a module id does between builds.
        self.trial("two", "001", build(a=2), 800, driver=build(literal="rebuilt"))
        self.assertEqual([len(c.programs) for c in tool["cohorts"](self.index())], [4])
        self.trial("three", "001", build(a=3), 700, driver=build(b=9))
        self.assertEqual([len(c.programs) for c in tool["cohorts"](self.index())], [4, 1])

    def test_old_run_without_probe_digest_is_named(self):
        self.trial("one", "001", build(), 1000, probe=None)
        self.assertIn("no probe digest", self.index()["rejected"][0]["reason"])

    def test_rerun_keeps_readings_after_scratch_is_removed(self):
        import shutil
        self.square()
        index = self.index()
        shutil.rmtree(self.root / "one")
        self.trial("two", "001", build(b=2), 940)
        self.assertEqual(tool["update"](index, [self.root], jobs=1, meter=meter), (4, 1))
        self.assertEqual(tool["show"](index, self.a, None, [], [])["answers"][0]["measured"]["median"], 900)

    def test_ranks_only_unmeasured_savings(self):
        # One-method edits calibrate the band, each on two backgrounds.
        self.square()
        for i in range(2, 25):
            self.trial("grid", f"{i:03}", build(b=i), 1000 - i)
            self.trial("grid", f"{i + 100}", build(a=1, b=i), round(0.9 * (1000 - i)))
        self.trial("grid", "900", build(b=40), 800)
        self.trial("grid", "901", build(b=41), 1200)
        (answer,) = tool["suggest"](self.index(), self.a, 9, [])
        self.assertIsNotNone(answer["limit"])
        self.assertAlmostEqual(answer["rows"][0]["change"], -20)
        self.assertTrue(answer["rows"][0]["after"].endswith("900"))
        self.assertTrue(all(r["change"] < -answer["limit"] for r in answer["rows"]))
        self.assertFalse(any(r["after"].endswith("901") for r in answer["rows"]))

    def test_demotes_savings_that_reverse_on_another_input(self):
        self.square()
        for i in range(2, 25):
            self.trial("grid", f"{i:03}", build(b=i), 1000 - i)
            self.trial("grid", f"{i + 100}", build(a=1, b=i), round(0.9 * (1000 - i)))
        self.trial("grid", "900", build(b=40), 800)
        self.trial("grid", "901", build(b=41), 850)
        self.trial("long", "001", build(), 5000)
        self.trial("long", "002", build(b=40), 5100)
        path = self.root / "long/summary.json"
        report = json.loads(path.read_text())
        report["control"]["input"] = "j" * 64
        path.write_text(json.dumps(report))
        (answer,) = tool["suggest"](self.index(), self.a, 99, [])
        self.assertTrue(answer["rows"][0]["after"].endswith("901"))
        self.assertEqual(answer["reversing"], 1)
        self.assertTrue(answer["rows"][-1]["reverses"])
        self.assertTrue(answer["rows"][-1]["after"].endswith("900"))

    def test_quantile_never_understates_coverage(self):
        self.assertEqual(tool["quantile"]([1, 2, 3, 4], 0.5), 2)
        self.assertEqual(tool["quantile"](range(1, 11), 0.9), 9)
        self.assertEqual(tool["quantile"]([5], 0.95), 5)


class ComparisonTests(Archive):
    """Transfer between inputs and sums of parts."""

    def test_older_index_keeps_its_own_rule(self):
        self.square()
        index = self.index()
        del index["revision"]
        path = self.root / "index.json"
        path.write_text(json.dumps(index))
        old = tool["load"](path)
        self.assertEqual(old["revision"], 1)
        self.trial("two", "001", build(a=9), 800)
        seen = []
        from unittest.mock import patch
        real = code["fingerprint"]
        with patch.dict(code, fingerprint=lambda data, revision: seen.append(revision) or real(data, revision)):
            tool["update"](old, [self.root], jobs=1, meter=meter)
        self.assertEqual(set(seen), {1})
        path.write_text(json.dumps(index | dict(revision=99)))
        with self.assertRaisesRegex(ValueError, "newer version"):
            tool["load"](path)

    def test_suggests_repeats_only_when_noise_could_explain_it(self):
        self.square()
        both = self.trial("one", "004", build(a=1, b=1), 849)
        self.trial("noise", "001", build(b=9), 1000)
        self.trial("noise", "002", build(b=9), 1010)
        (small,) = tool["interact"](self.index(), both, self.base, [])["answers"]
        self.assertEqual(small["swings"], [1, 1])
        self.assertEqual({r["name"] for r in small["repeat"]}, {"combination", "reference", "A", "B"})
        big = self.trial("one", "005", build(a=1, b=1, extra=1), 500)
        extra = self.trial("one", "006", build(extra=1), 990)
        parts = [[str(self.a)], [str(self.b)], [str(extra)]]
        (large,) = tool["interact"](self.index(), big, self.base, parts)["answers"]
        self.assertEqual((large["swings"], large["repeat"]), ([0, 1], []))

    def long(self, batch):
        """Mark a batch as measured on the longer input."""
        path = self.root / batch / "summary.json"
        report = json.loads(path.read_text())
        report["control"]["input"] = "j" * 64
        path.write_text(json.dumps(report))

    def longer(self, key, dll, count, **extra):
        folder = self.trial("long", key, dll, count, **extra)
        text = (folder / "stdout").read_text().replace("1,234", "9,234")
        (folder / "stdout").write_text(text)
        self.long("long")
        return folder

    def test_reports_held_reversed_and_waiting_savings(self):
        self.square()
        c = self.trial("one", "004", build(a=1, b=1), 855)
        late = self.trial("one", "005", build(a=3), 1010)
        self.longer("001", build(), 5000)
        self.longer("002", build(a=1), 4800)
        self.longer("003", build(b=1), 5100)
        self.longer("005", build(a=3), 4700)
        result = tool["transfer"](self.index(), [], self.base)
        found = {Path(r["path"]).name: r for r in result["measured"]}
        self.assertEqual({k: r["status"] for k, r in found.items()},
                         {"002": "held", "003": "reversed", "005": "late saving"})
        self.assertAlmostEqual(found["002"]["retained"], 0.4)
        self.assertEqual(found["003"]["long"]["difference"], 100)
        (waiting,) = result["waiting"]
        self.assertEqual((waiting["path"], waiting["runner"]), (str(c), str(c)))
        # Three past pairs say nothing about the next one.
        self.assertIsNone(waiting["similar"]["held"])
        self.assertTrue(late.exists())

    def test_unmeasured_reference_gives_no_long_comparison(self):
        self.square()
        self.longer("002", build(a=1), 4800)
        self.longer("003", build(b=1), 5100)
        result = tool["transfer"](self.index(), [self.a], self.base)
        self.assertEqual(result["measured"], [])
        self.assertIsNone(result["reference"]["long"])
        self.assertEqual(result["waiting"][0]["status"], "reference missing")

    def test_past_record_excludes_hidden_runs(self):
        self.square()
        for key, dll, n in (("001", build(), 5000), ("002", build(a=1), 4800), ("003", build(b=1), 5100)):
            self.longer(key, dll, n)
        index = self.index()
        self.assertEqual(tool["transfer"](index, [], None)["pairs"], 2)
        result = tool["transfer"](index, [], self.base, ["long/003"])
        self.assertEqual(result["pairs"], 1)
        self.assertEqual([Path(r["path"]).name for r in result["waiting"]], ["003"])

    def test_record_is_oriented_by_the_short_input_only(self):
        # The newer build is slower on the short input, so the pair is turned around.
        self.trial("one", "001", build(), 1000)
        self.trial("one", "002", build(a=1), 1250)
        self.longer("001", build(), 5000)
        self.longer("002", build(a=1), 4000)
        (row,) = tool["transfer"](self.index(), [], None)["reversals"]
        self.assertAlmostEqual(row["short"], -20)
        self.assertAlmostEqual(row["long"], 25)
        self.assertTrue(row["before"].endswith("002"))

    def test_part_of_a_measured_combination_ranks_last(self):
        self.square()
        self.trial("one", "004", build(a=1, b=1), 850)
        other = self.trial("one", "005", build(a=2), 990)
        self.longer("001", build(), 5000)
        self.longer("004", build(a=1, b=1), 4000)
        waiting = tool["transfer"](self.index(), [], self.base)["waiting"]
        self.assertEqual(waiting[0]["path"], str(other))
        self.assertEqual([len(r["inside"]) for r in waiting], [0, 1, 1])

    def test_only_one_input_is_an_error(self):
        self.square()
        with self.assertRaisesRegex(ValueError, "short and long"):
            tool["transfer"](self.index(), [], self.base)

    def test_sum_of_parts_against_the_real_combination(self):
        self.square()
        both = self.trial("one", "004", build(a=1, b=1), 870)
        index = self.index()
        named = tool["interact"](index, both, self.base, [[str(self.a)], [str(self.b)]])
        found = tool["interact"](index, both, self.base, [])
        for result in (named, found):
            (answer,) = result["answers"]
            self.assertEqual((answer["sum"], answer["combination"], answer["extra"]), (-150, -130, 20))
            self.assertTrue(answer["additive_test"])
            self.assertEqual(answer["missing"], [])
        self.assertFalse(found["given"])

    def test_swings_count_every_reading(self):
        self.square()
        both = self.trial("one", "004", build(a=1, b=1), 870)
        for i, n in enumerate((1000, 1000, 1100)):
            self.trial("repeat", f"{i:03}", build(), n)
        (answer,) = tool["interact"](self.index(), both, self.base, [])["answers"]
        # The first two readings agree. Only the last one jumps by ten percent.
        self.assertEqual(tool["cohorts"](self.index())[0].noise(), [0])
        self.assertEqual(answer["swings"], [1, 1])

    def test_missing_part_leaves_the_sum_unknown(self):
        self.square()
        both = self.trial("one", "004", build(a=1, b=1), 870)
        result = tool["interact"](self.index(), both, self.base, [[str(self.a)], [str(self.b)]], ["one/003"])
        (answer,) = result["answers"]
        self.assertIsNone(answer["sum"])
        self.assertNotIn("extra", answer)
        self.assertEqual([m["name"] for m in answer["missing"]], ["B"])

    def test_hidden_combination_still_gets_a_sum(self):
        self.square()
        both = self.trial("one", "004", build(a=1, b=1), 870)
        (answer,) = tool["interact"](self.index(), both, self.base, [], ["one/004"])["answers"]
        self.assertEqual((answer["sum"], answer["combination"]), (-150, None))
        self.assertEqual([m["name"] for m in answer["missing"]], ["A+B"])

    def test_parts_from_another_background_are_marked(self):
        self.square()
        base = self.trial("one", "004", build(extra=1), 1000)
        both = self.trial("one", "005", build(a=1, b=1, extra=1), 700)
        parts = [[str(self.a), str(self.base)], [str(self.b), str(self.base)]]
        result = tool["interact"](self.index(), both, base, parts)
        self.assertEqual(result["mixed"], ["A", "B"])
        self.assertEqual([p["background"] for p in result["code"]["parts"]], [1, 1])
        (answer,) = result["answers"]
        self.assertEqual(answer["extra"], -150)
        self.assertEqual([m["name"] for m in answer["missing"]], ["A", "B"])
        self.assertTrue(all(m["buildable"] and not m["runner"] for m in answer["missing"]))

    def test_merged_and_foreign_code_is_not_called_an_interaction(self):
        self.square()
        other = self.trial("one", "004", build(a=2), 980)
        merged = self.trial("one", "005", build(a=3, b=1), 800)
        parts = [[str(self.a)], [str(other)], [str(self.b)]]
        result = tool["interact"](self.index(), merged, self.base, parts)
        (shared,) = result["code"]["shared"]
        self.assertEqual((shared["parts"], shared["version"]), ([0, 1], "merged"))
        self.assertFalse(result["answers"][0]["additive_test"])
        self.assertFalse(next(m for m in result["answers"][0]["missing"] if m["name"] == "A+B")["buildable"])
        partial = tool["interact"](self.index(), merged, self.base, [[str(self.b)]])
        self.assertEqual(len(partial["code"]["unexplained"]), 1)
        self.assertFalse(partial["answers"][0]["additive_test"])
        self.assertIn(str(self.a), [x["path"] for x in partial["leads"]])

    def test_edits_missing_from_the_combination_are_not_changed_members(self):
        self.square()
        wide = self.trial("one", "004", build(a=1, extra=1), 890)
        both = self.trial("one", "005", build(a=1, b=1), 800)
        result = tool["interact"](self.index(), both, self.base, [[str(wide)], [str(self.b)]])
        code = result["code"]
        self.assertEqual((code["exact"], code["changed"], code["altered"]), (2, 2, []))
        self.assertEqual(len(code["dropped"]), 1)
        self.assertFalse(result["answers"][0]["additive_test"])
        with contextlib.redirect_stdout(io.StringIO()) as out:
            tool["print_interact"](result)
        self.assertIn("2 of 2 changed members match a part exactly.", out.getvalue())
        self.assertIn("not by the combination (1)", out.getvalue())

    def test_disjoint_parts_beyond_one_round(self):
        def program(indices):
            return assembly({f"m{i}": ([NOP] if i in indices else []) + [RET] for i in range(17)})
        base = self.trial("one", "001", program([]), 1000)
        whole = self.trial("one", "002", program(range(17)), 830)
        for i in range(17):
            self.trial("solo", f"{i:03}", program([i]), 990)
        result = tool["interact"](self.index(), whole, base, [])
        self.assertEqual(len(result["parts"]), 17)
        self.assertEqual(result["answers"][0]["extra"], 0)
        with contextlib.redirect_stdout(io.StringIO()) as out:
            tool["print_interact"](result)
        self.assertIn("matches the sum", out.getvalue())

    def test_repeated_part_does_not_double_count_a_saving(self):
        self.square()
        both = self.trial("one", "004", build(a=1, b=1), 870)
        with self.assertRaisesRegex(ValueError, "duplicate part"):
            tool["interact"](self.index(), both, self.base, [[str(self.a)], [str(self.b)], [str(self.a)]])

    def test_three_parts_show_the_measured_pair(self):
        self.square()
        third = self.trial("one", "004", build(extra=1), 990)
        pair = self.trial("one", "005", build(a=1, b=1), 830)
        whole = self.trial("one", "006", build(a=1, b=1, extra=1), 820)
        parts = [[str(self.a)], [str(self.b)], [str(third)]]
        (answer,) = tool["interact"](self.index(), whole, self.base, parts)["answers"]
        self.assertEqual(answer["extra"], -20)
        (row,) = answer["partial"]
        self.assertEqual((row["name"], row["extra"], row["path"]), ("A+B", -20, str(pair)))
        self.assertEqual([m["name"] for m in answer["missing"]], ["A+C", "B+C"])

    def test_declared_copies_are_optional_and_keep_their_origin(self):
        self.square()
        origin = self.root / "elsewhere/003"
        copy = self.trial("pack", "009", build(a=5), 700, reused=str(origin))
        self.assertEqual(len(self.index()["readings"]), 3)
        index = self.index()
        tool["update"](index, [self.root], jobs=1, meter=meter, copies=True)
        (row,) = [r for r in index["readings"] if "copy_of" in r]
        self.assertEqual((row["path"], row["copy_of"]), (str(copy), str(origin)))
        # Hiding the original also hides its copy.
        self.assertEqual(sum(len(c.programs) for c in tool["cohorts"](index, ["elsewhere"])), 3)

    def test_original_replaces_an_indexed_copy(self):
        import shutil
        self.square()
        outside = Path(self.enterContext(tempfile.TemporaryDirectory()))
        shutil.copytree(self.root / "one/002", outside / "002")
        row = json.loads((self.root / "one/summary.json").read_text())["results"][1]
        summary = dict(control=dict(input="i" * 64, lean="4.38"), version="valgrind-3.26.0",
                       results=[dict(row, reused="one/002")])
        (outside / "summary.json").write_text(json.dumps(summary))
        index = tool["empty"]()
        for root in (outside, self.root, outside):
            tool["update"](index, [root], jobs=1, meter=meter, copies=True)
        self.assertEqual(len(index["readings"]), 3)
        self.assertFalse(any("copy_of" in r for r in index["readings"]))
        self.assertEqual(index["rejected"], [])

    def test_copy_date_is_never_a_backtest_target(self):
        self.square()
        self.trial("pack", "004", build(a=1, b=1), 860, reused="elsewhere")
        index = self.index()
        tool["update"](index, [self.root], jobs=1, meter=meter, copies=True)
        self.assertEqual(len(tool["cohorts"](index)[0].programs), 4)
        self.assertEqual(tool["cohorts"](index)[0].backtest(), [])


if __name__ == "__main__":
    unittest.main()
