"""Contract for step attribution across matched, nested input measurements."""

from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

tool = runpy.run_path(str(Path(__file__).with_name("prefix-gains.py")))


def pair(name, a, b):
    def row(n):
        return dict(instructions=n, source=name, runner=name, settings={}, probe="shim", version="v",
                    costs=dict(copy_fill=n // 3, other_named=0, unnamed=n - n // 3))
    return name, row(a), row(b)


class PrefixTests(unittest.TestCase):
    def test_marginal_and_cumulative_savings(self):
        _, winner, reversal, fixed = tool["ledger"]([
            pair("base", 100, 500), pair("group", 95, 475), pair("cache", 90, 480), pair("fixed", 87, 477)])
        self.assertEqual(winner["growth"], 20)
        self.assertTrue(reversal["reversal"])
        self.assertEqual(reversal["long"]["increment"], -5)
        self.assertEqual(sum(reversal["long"]["by_cost"].values()), -5)
        self.assertEqual(reversal["long"]["net"], 20)
        self.assertEqual(fixed["growth"], 0)
        self.assertEqual(fixed["short"]["net"], 13)

    def test_costs_reconcile_or_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "count"
            raw = ("events: Ir\nfl=libc\nfn=__memset_avx2_unaligned_erms\n23 10\n24 2\n"
                   "fn=memcpy@@GLIBC\n0 4\nfn=memcmp\n0 3\nfl=???\nfn=???\n0 21\nsummary: 40\n")
            path.write_text(raw)
            self.assertEqual(tool["breakdown"](path, 40), dict(copy_fill=16, other_named=3, unnamed=21))
            with self.assertRaisesRegex(ValueError, "add up"):
                tool["breakdown"](path, 41)
            for bad in (raw.replace("Ir", "Ir Dr"), raw.replace("fn=???\n", ""), raw + "0 -5\n"):
                path.write_text(bad)
                with self.assertRaises(ValueError):
                    tool["breakdown"](path, 40)

    def test_require_identical_runner_and_meter(self):
        for k in ("runner", "probe", "source", "version", "settings"):
            row = pair("arm", 90, 490)
            row[2][k] = "other"
            with self.assertRaisesRegex(ValueError, "same measured runner"):
                tool["ledger"]([row])
        row = pair("arm", 90, 490)
        row[1]["version"] = row[2]["version"] = "different"
        with self.assertRaisesRegex(ValueError, "meters"):
            tool["ledger"]([pair("base", 100, 500), row])

    def test_reject_missing_evidence(self):
        with patch.dict(tool["status"], snapshot=lambda *args: dict(ready=False, failed={"002": "bad count"})):
            with self.assertRaisesRegex(ValueError, "bad count"):
                tool["load"]({}, "bad", "002")

    def test_different_final_byte_or_same_input_is_not_growth(self):
        control = dict(lean="x", source="same", instrument="shim", settings={})
        with tempfile.TemporaryDirectory() as tmp, patch.dict(tool["status"]["meter"]["batch"],
                                                              control=lambda p: control):
            a, b = Path(tmp) / "short", Path(tmp) / "long"
            a.mkdir()
            b.mkdir()
            (a / "sample.ndjson").write_bytes(b"abc")
            for data in (b"abc", b"ab", b"abdmore"):
                (b / "sample.ndjson").write_bytes(data)
                with self.assertRaises(ValueError):
                    tool["sessions"](a, b)
            (b / "sample.ndjson").write_bytes(b"abcmore")
            self.assertEqual(tool["sessions"](a, b)[1]["path"], str(b))


if __name__ == "__main__":
    unittest.main()
