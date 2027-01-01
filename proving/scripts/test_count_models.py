"""Run with python3 -B proving/scripts/test_count_models.py."""

import copy
import hashlib
import io
import json
import os
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
import zlib
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
count = runpy.run_path(str(Path(__file__).with_name("count-models.py")))
Unfit = count["Unfit"]
LISTED, DATA = (json.loads((ROOT / count[name]).read_text(encoding="utf-8")) for name in ("LIST", "DATA"))
ANSWERS = "about\tx\nbegin\t1 A()\nModel\t1 A()\t0\t0\t\nbegin\t2 B()\nCondition\t2 B()\t0\t0\t\nbegin\t3 C()\nGeneric\t3 C()\t0\t0\t\nbegin\t4 D()\nRefused\t4 D()\t0\t0\ta static field that can change\n"


def piece(library, part=1, of=1, **more):
    return {"library": library, "part": part, "of": of, "model": 2, "condition": 1, "generic": 3, "refused": {"calls": 4}, **more}


def small():
    """A list with two libraries, and what was known before the count."""
    listed = {"libraries": [{"name": "One", "from": "One 1.0.0"}, {"name": "Two", "version": ".NET 10.0.16", "from": "Pack 10.0.16"}]}
    return listed, {"libraries": {}, "history": [{"version": "1.0.0", "date": "2026-12-01", "models": 5}], "by hand": DATA["by hand"]}


def counted(version="1.1.0", before=None, **more):
    listed, first = small()
    whole = count["together"]([piece("One", **more), piece("Two", 1, 2), piece("Two", 2, 2), piece("Diesis.Core")], listed)
    return count["keep"](whole, listed, before or first, version, "2027-01-02", "4.38.0")


class CountTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def test_the_list_and_the_figures_have_the_same_libraries(self):
        versions = {library["name"]: library.get("version") or library["from"].split()[1] for library in LISTED["libraries"]}
        self.assertEqual({name: row["version"] for name, row in DATA["libraries"].items()}, versions)
        for library in LISTED["libraries"]:
            for key in (library["from"], *(need.rsplit(" ", 1)[0] for need in library.get("needs", []))):
                self.assertRegex(LISTED["sha256"][key], r"^[0-9a-f]{64}$")

    def test_each_reason_has_one_group(self):
        for reason, group in {"the missing assembly Serilog": "no code", "a static field that can change": "static", "the field _a (the field _b (a call of a delegate))": "calls", "the instruction isinst": "types",
                              "the instruction conv.u": "memory", "the field _siInfo that is null": "null", "an array that others can reach": "shared", "something new": "other"}.items():
            self.assertEqual(count["group"](reason), group, reason)

    def test_every_method_of_a_report_is_counted_once(self):
        report = self.folder / "One.1-of-1.tsv"
        report.write_text(ANSWERS, encoding="utf-8")
        self.assertEqual(count["sums"](report), ({"model": 1, "condition": 1, "generic": 1, "refused": {"static": 1}}, []))

    def test_a_method_without_an_answer_is_a_fault_and_not_refused(self):
        report = self.folder / "One.1-of-1.tsv"
        for more, said in (("begin\t5 E()\nBroken\t5 E()\t0\t0\tNullReferenceException: no\n", "5 E() NullReferenceException: no"), ("Died\t5 E()\t0\t0\tthe process ended\n", "5 E() the process ended"),
                           ("begin\t5 E()\n", "5 methods were begun, and 4 have an answer"), ("Perhaps\t5 E()\t0\t0\t\n", "5 E()")):
            report.write_text(ANSWERS + more, encoding="utf-8")
            counted, faults = count["sums"](report)
            self.assertEqual(sum(counted["refused"].values()), 1)
            self.assertIn(said, faults[0])

    def fake(self, script):
        """A stand-in for dotnet, whose fourth argument is the report."""
        (self.folder / "dotnet").write_text(f"#!/bin/sh\nreport=$5\n{script}\n", encoding="utf-8")
        (self.folder / "dotnet").chmod(0o755)
        return mock.patch.dict(os.environ, {"PATH": f"{self.folder}{os.pathsep}{os.environ['PATH']}"})

    def ask(self):
        return count["ask"](Path("count.dll"), (Path("One.dll"), Path("net")), self.folder / "One.1-of-1.tsv", 0, 1)

    def test_a_method_that_takes_the_process_with_it_does_not_end_the_count(self):
        first, rest = ANSWERS.split("begin\t3")
        (self.folder / "first").write_text(f"{first}begin\t3 C()\n", encoding="utf-8")
        (self.folder / "rest").write_text(f"Died\t3 C()\t0\t0\tthe process ended while the method ran\nbegin\t4{rest.split('begin' + chr(9) + '4')[1]}", encoding="utf-8")
        with self.fake(f'if [ -e "$report" ]; then cat "{self.folder}/rest" >> "$report"; exit 1; fi; cat "{self.folder}/first" > "$report"; kill -9 $$'):
            counted, faults = self.ask()
        self.assertEqual((counted["model"], counted["refused"], len(faults)), (1, {"static": 1}, 1))
        self.assertIn("3 C() the process ended", faults[0])

    def test_a_program_that_does_not_run_is_asked_only_once(self):
        with self.fake(f'echo x >> "{self.folder}/asked"; echo no such framework >&2; exit 150'), self.assertRaisesRegex(Unfit, "no such framework"):
            self.ask()
        self.assertEqual((self.folder / "asked").read_text(), "x\n")
        # It begins a report, and never gets further.
        with self.fake(f'echo x >> "{self.folder}/asked"; [ $(wc -l < "{self.folder}/asked") -lt 9 ] || exit 0; echo about > "$report"; exit 134'), self.assertRaises(Unfit):
            self.ask()
        self.assertEqual((self.folder / "asked").read_text(), "x\n" * 3)

    def test_an_error_of_the_program_is_a_fault(self):
        with self.fake(f'cp "{self.folder}/all" "$report"; echo Stranger was loaded >&2; exit 1'):
            (self.folder / "all").write_text(ANSWERS, encoding="utf-8")
            self.assertIn("Stranger was loaded", self.ask()[1][0])

    def test_each_part_is_there_once(self):
        listed, _ = small()
        good = [piece("One"), piece("Two", 1, 2), piece("Two", 2, 2), piece("Diesis.Core")]
        self.assertEqual(count["together"](good, listed)["Two"], {"model": 4, "condition": 2, "generic": 6, "refused": {"calls": 8}})
        for wrong in (good[1:], good[:2] + good[3:], [*good, piece("One")], [*good, piece("Three")], [*good[:2], piece("Two", 2, 3), good[3]], good[:3]):
            with self.assertRaises(Unfit):
                count["together"](wrong, listed)

    def test_a_count_is_added_to_the_history(self):
        new = count["checked"](counted(), small()[1])
        self.assertEqual([(row["version"], row["models"]) for row in new["history"]], [("1.0.0", 5), ("1.1.0", 9)])
        self.assertEqual((new["reasons"]["calls"], new["kernel"], new["libraries"]["Two"]["version"]), (12, {"lean": "4.38.0", "model": 2, "condition": 1, "generic": 3, "refused": 4}, ".NET 10.0.16"))
        later = count["checked"](counted("1.2.0", new, model=3, condition=0), new)
        self.assertEqual([row["version"] for row in later["history"]], ["1.0.0", "1.1.0", "1.2.0"])
        again = count["checked"](counted("1.1.0", new, model=1, refused={"calls": 5}), new)
        self.assertEqual([(row["version"], row["models"]) for row in again["history"]], [("1.0.0", 5), ("1.1.0", 8)])

    def test_a_count_changes_nothing_else(self):
        before = counted()

        def person(data):
            data["by hand"]["proofs about the kernel"]["methods"] = 8

        def earlier(data):
            data["history"][0]["models"] = 4

        def fewer(data):
            data["libraries"]["One"]["generic"] -= 1

        def other(data):
            data["libraries"]["One"]["version"] = "1.0.1"

        def older(data):
            data["version"] = data["history"][-1]["version"] = "0.9.0"

        for change in (person, earlier, fewer, other, older):
            new = counted("1.2.0", copy.deepcopy(before))
            self.assertEqual(count["checked"](new, before), new)
            change(new)
            with self.assertRaises(Unfit, msg=change.__name__):
                count["checked"](new, before)

    def test_what_comes_from_elsewhere_has_to_have_the_form_that_we_expect(self):
        def put(path, value):
            def change(data):
                for key in path[:-1]:
                    data = data[key]
                data[path[-1]] = value
            return change

        row = {"version": "1.0.0", "model": 0, "condition": 0, "generic": 0, "refused": 0}
        for path, value in ((["version"], "1.1.0 <b>"), (["counted"], "today"), (["more"], 1), (["reasons", "calls"], 11), (["reasons", "calls"], "12"), (["reasons", "new"], 0), (["libraries", "[a](https://example.org)"], row),
                            (["libraries", "One", "version"], "1.0.0 | 9"), (["libraries", "One", "model"], -1), (["libraries", "One", "model"], True), (["libraries", "One", "more"], 1), (["kernel", "lean"], "4 | x"), (["kernel", "model"], 1.5), (["kernel", "condition"], True),
                            (["history", 1, "models"], 10), (["history", 0, "date"], "<i>"), (["history", 0, "more"], "text")):
            data = json.loads(json.dumps(counted()))
            count["checked"](data)
            put(path, value)(data)
            with self.assertRaises((Unfit, KeyError, TypeError), msg=str(path)):
                count["checked"](data)

    def test_a_download_has_the_bytes_that_the_list_names(self):
        sha = hashlib.sha256(b"right").hexdigest()
        with mock.patch("urllib.request.urlopen", side_effect=lambda url, timeout: io.BytesIO(b"right")) as asked:
            self.assertEqual(count["download"]("One 1.0.0", sha, self.folder), b"right")
            self.assertEqual(count["download"]("One 1.0.0", sha, self.folder), b"right")
            self.assertEqual(asked.call_count, 1)
            (self.folder / "one.1.0.0.nupkg").write_bytes(b"wrong")
            self.assertEqual(count["download"]("One 1.0.0", sha, self.folder), b"right")
            self.assertEqual([call.args[0] for call in asked.call_args_list], ["https://api.nuget.org/v3-flatcontainer/one/1.0.0/one.1.0.0.nupkg"] * 2)
        with mock.patch("urllib.request.urlopen", side_effect=lambda url, timeout: io.BytesIO(b"wrong")), self.assertRaisesRegex(Unfit, "SHA-256"):
            count["download"]("Two 1.0.0", sha, self.folder)
        self.assertFalse((self.folder / "two.1.0.0.nupkg").exists())

    def test_nothing_is_unpacked_outside_of_its_folder(self):
        count["unpack"]([("lib/net10.0/One.dll", b"1"), ("../../Two.dll", b"2")], self.folder / "in")
        self.assertEqual({path.relative_to(self.folder).as_posix() for path in self.folder.rglob("*.dll")}, {"in/One.dll", "in/Two.dll"})
        for name in ("lib/run.sh", "lib/..", "a\\..\\b.dll"):
            with self.assertRaises(Unfit, msg=name):
                count["unpack"]([(name, b"")], self.folder / "in")

    def test_the_libraries_in_a_single_program_are_read(self):
        sign = bytes.fromhex("8b1202b96a612038727b930214d7a03213f5b9e6efae3318ee3b2dce24b36aae")
        text = lambda words: bytes([len(words)]) + words.encode()

        def program(version=6, size=5):
            packed = zlib.compress(b"12345" * 9, wbits=-15)
            body = b"start" + b"plain" + packed
            files = struct.pack("<qqqB", 5, size, 0, 1) + text("One.dll") + struct.pack("<qqqB", 10, 45, len(packed), 1) + text("Two.dll") + struct.pack("<qqqB", 5, 5, 0, 0) + text("settings.json")
            header = struct.pack("<IIi", version, 0, 3) + text("id") + bytes(40) + files
            return body + header + struct.pack("<q", len(body)) + sign

        self.assertEqual(count["in_program"](program()), {"One.dll": b"plain", "Two.dll": b"12345" * 9})
        for wrong in (program(version=5), program(size=500)):
            with self.assertRaises(Unfit):
                count["in_program"](wrong)


class PageTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        names = [count["DATA"], count["PAGE"], count["README"], count["DRAW"], count["LIST"], count["PROJECT"], "docs/images/arena.json", "proving/scripts/count-models.py"]
        for name in (*names, *(f"docs/images/{path.name}" for path in (ROOT / "docs/images").glob("*.svg"))):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, self.root / name)

    def run_script(self, *arguments):
        return subprocess.run([sys.executable, "-B", str(self.root / "proving/scripts/count-models.py"), *arguments], capture_output=True, text=True)

    def read(self, name):
        return (self.root / name).read_text(encoding="utf-8")

    def next_count(self):
        """What a count for the next version could find: one model more."""
        data = copy.deepcopy(DATA)
        row = next(row for row in data["libraries"].values() if row["refused"])
        row["model"], row["refused"] = row["model"] + 1, row["refused"] - 1
        data["reasons"][max(data["reasons"], key=data["reasons"].get)] -= 1
        data.update(version="9.9.9", counted="2027-02-03")
        data["history"].append({"version": "9.9.9", "date": "2027-02-03", "models": data["history"][-1]["models"] + 1})
        return data

    def test_the_pages_are_written_from_the_figures(self):
        self.assertEqual(self.run_script("--offline").stdout, "Nothing to change.\n")
        new, models = self.root / "new.json", f"{DATA['history'][-1]['models'] + 1:,}"
        new.write_text(json.dumps(self.next_count()), encoding="utf-8")
        self.assertEqual(self.run_script("--take", str(new)).returncode, 0)
        page, readme = self.read(count["PAGE"]), self.read(count["README"])
        self.assertIn("Last counted for version 9.9.9, on 3 February 2027.", page)
        self.assertIn(f"| 9.9.9 | 3 February 2027 | {models} |", page)
        for text in (page, readme, self.read("docs/images/progress-dark.svg")):
            self.assertIn(models, text)
        self.assertEqual(json.loads(self.read(count["DATA"]))["version"], "9.9.9")

    def test_a_fault_leaves_everything_as_it_was(self):
        new = self.root / "new.json"
        new.write_text(json.dumps(self.next_count()), encoding="utf-8")
        for name, before, after in ((count["README"], '<a id="know-thyself"></a>', '<a id="other"></a>'), (count["PAGE"], "<!-- end of the libraries -->", ""), (count["PAGE"], "<!-- end of the count -->\n", "<!-- end of the count -->\n" * 2), (count["PAGE"], "**A model is not a proof.**", "Of these, 98,765 are easy.")):
            text = self.read(name)
            (self.root / name).write_text(text.replace(before, after), encoding="utf-8")
            files = {path: path.read_bytes() for path in self.root.rglob("*") if path.is_file()}
            run = self.run_script("--take", str(new))
            self.assertEqual(run.returncode, 1, run.stdout)
            self.assertIn("Nothing was written", run.stderr)
            self.assertEqual({path: path.read_bytes() for path in self.root.rglob("*") if path.is_file()}, files)
            (self.root / name).write_text(text, encoding="utf-8")

    def test_a_version_is_not_counted_twice_by_mistake(self):
        project = self.read(count["PROJECT"])
        version = project.split("<Version>")[1].split("<")[0]
        (self.root / count["PROJECT"]).write_text(project.replace(f"<Version>{version}<", f"<Version>{DATA['version']}<"), encoding="utf-8")
        run = self.run_script()
        self.assertEqual((run.returncode, run.stdout), (1, ""))
        self.assertIn("has its numbers already", run.stderr)

    def test_a_number_in_a_sentence_of_a_person_has_to_be_true(self):
        say = lambda text: count["numbers_by_a_person"](text)
        self.assertEqual(say("Version 2.1.1 on .NET 11, [255](https://example.org/9) on 3 May 2027, `int[19]` and Lean 4.38.0 have 1,234, and with a SHA-256 another 56, 7 %."), ["1,234", "56", "7 %"])
        self.assertEqual(say("<!-- the count: written by proving/scripts/count-models.py -->\n17\n<!-- end of the count -->\n18"), ["18"])
        known, last = count["true_numbers"](DATA), DATA["history"][-1]["models"]
        self.assertTrue({f"{last:,}", f"{len(DATA['libraries'])}"} <= known)
        # What somebody counted for a version goes with the count of that version.
        other = copy.deepcopy(DATA)
        other["by hand"]["numbers in sentences"] = [{"version": DATA["version"], "models": last, "numbers": [987654]}]
        self.assertIn("987,654", count["true_numbers"](other))
        other["history"][-1]["models"] += 1
        self.assertNotIn("987,654", count["true_numbers"](other))

    def test_the_picture_has_the_versions_for_which_there_is_room(self):
        draw = runpy.run_path(str(ROOT / count["DRAW"]))
        shown = lambda *versions: [row[0] for row in draw["versions"]({"history": [{"version": version, "date": "2027-01-02", "models": 1} for version in versions]})]
        self.assertEqual(shown("2.0.0", "2.1.0", "2.1.1", "2.2.0"), ["2.0.0", "2.1.1", "2.2.0"])
        self.assertEqual(shown("2.0.0", "2.1.0", "2.1.1", "2.2.0", "2.3.0", "2.4.0", "2.5.0", "3.0.0"), ["2.0.0", "2.3.0", "2.4.0", "2.5.0", "3.0.0"])


if __name__ == "__main__":
    unittest.main()
