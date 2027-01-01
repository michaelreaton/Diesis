"""Run with python3 -B proving/scripts/test_count_models.py."""

import copy
import hashlib
import io
import json
import os
import re
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
import zipfile
import zlib
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
count = runpy.run_path(str(Path(__file__).with_name("count-models.py")))
Unfit = count["Unfit"]
LISTED, DATA = (json.loads((ROOT / count[name]).read_text(encoding="utf-8")) for name in ("LIST", "DATA"))
NOW = {name: "4.38.0" if name == "lean" else f"{i:040x}" for i, name in enumerate(count["FROM"])}


def answers(*kinds):
    """A report with a method for each answer. No two kinds are there equally often, so that none can be taken for another."""
    return f"about\tcount\tx 0 1\t{len(kinds)}\n" + "".join(f"begin\t{i} M()\n{kind}\t{i} M()\t0\t0\t{'a static field that can change' if kind == 'Refused' else ''}\n" for i, kind in enumerate(kinds))


ANSWERS = answers("Model", "Model", "Model", "Condition", "Condition", "Generic", "Refused", "Refused", "Refused", "Refused")
SUMS = {"methods": 10, "model": 3, "condition": 2, "generic": 1, "refused": {"static": 4}}


def of(n, report=ANSWERS):
    """The same report, whose first line says that its part has `n` methods."""
    return report.replace("\t10\n", f"\t{n}\n", 1)


def piece(library, part=1, of=1, **more):
    return {"library": library, "part": part, "of": of, "methods": 10, "model": 2, "condition": 1, "generic": 3, "refused": {"calls": 4}, **more}


def tally(*pieces, **other):
    return {"counted from": NOW | other, "pieces": list(pieces)}


def small():
    """A list with two libraries, and what was known before the count."""
    listed = {"libraries": [{"name": "One", "from": "One 1.0.0"}, {"name": "Two", "version": ".NET 10.0.16", "from": "Pack 10.0.16"}]}
    return listed, {"libraries": {}, "history": [{"version": "1.0.0", "date": "2026-12-01", "models": 5}], "by hand": DATA["by hand"]}


def counted(version="1.1.0", before=None, **more):
    listed, first = small()
    whole = count["together"]([tally(piece("One", **more), piece("Two", 1, 2)), tally(piece("Two", 2, 2), piece("Diesis.Core"))], listed, NOW)
    return count["keep"](whole, listed, before or first, version, "2027-01-02", NOW)


def put(path, value):
    """A change of the data at one place."""
    def change(data):
        for key in path[:-1]:
            data = data[key]
        data[path[-1]] = value
    return change


def repository(root):
    """Makes a folder a repository of git with one commit, which has all that a count is made from."""
    for name in count["INPUTS"]:
        path = root / name
        if not path.exists():
            path = path / "Code.cs" if (ROOT / name).is_dir() else path
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("code", encoding="utf-8")
    (root / "scripts").mkdir(exist_ok=True)
    shutil.copy(ROOT / "scripts/check-lean-profiles.sh", root / "scripts")
    git(root, "init", "-q")
    commit(root)


def git(root, *command):
    subprocess.run(["git", "-C", str(root), "-c", "user.name=a", "-c", "user.email=a@example.org", "-c", "commit.gpgsign=false", *command], check=True, capture_output=True)


def commit(root):
    git(root, "add", "-A")
    git(root, "commit", "-q", "--allow-empty", "-m", "now")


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
        self.assertEqual(count["sums"](report, 0, 1), (SUMS, []))
        report.write_bytes(ANSWERS.replace("\n", "\r\n").encode())
        self.assertEqual(count["sums"](report, 0, 1), (SUMS, []))

    def test_a_report_has_as_many_answers_as_its_part_has_methods(self):
        report = self.folder / "One.1-of-1.tsv"
        for wrong in (of(11), of(9), ANSWERS.rsplit("begin\t", 1)[0]):
            report.write_text(wrong, encoding="utf-8")
            self.assertRegex(" and ".join(count["sums"](report, 0, 1)[1]), r"^One.1-of-1: \d+ methods have an answer, and the part has \d+$")
        report.write_text(ANSWERS, encoding="utf-8")
        for number, parts in ((1, 2), (0, 2), (1, 1)):
            self.assertRegex(" and ".join(count["sums"](report, number, parts)[1]), f"^One.1-of-1: it is part 0 of 1, and not {number} of {parts}$")
        for first in ("about\tx 0 1\t10", "about\tcheck\tx 0 1\t10", "about\tcount\tx\t10", "about\tcount\tx 0 1", "about\tcount\tx 0 1\t-10"):
            report.write_text(first + "\n" + ANSWERS.split("\n", 1)[1], encoding="utf-8")
            self.assertRegex(" and ".join(count["sums"](report, 0, 1)[1]), "^One.1-of-1: it does not say what it is about")

    def test_code_that_cannot_be_read_is_a_fault_where_the_list_does_not_name_it(self):
        report = self.folder / "One.1-of-1.tsv"
        for reason in ("code that cannot be read", "the field _a (code that cannot be read)", "a static constructor with a damaged token", "a damaged instruction", "the unreadable assembly Two"):
            report.write_text(of(11) + f"begin\t5f E()\nRefused\t5f E()\t0\t0\t{reason}\n", encoding="utf-8")
            self.assertEqual(count["sums"](report, 0, 1, ["5f E()"]), (SUMS | {"methods": 11, "refused": {"static": 4, count["group"](reason): 1} if count["group"](reason) != "static" else {"static": 5}}, []))
            for named in ((), ["5f F()"]):
                faults = count["sums"](report, 0, 1, named)[1]
                self.assertEqual((len(faults), reason in faults[0], "5f E()" in faults[0]), (1, True, True), reason)

    def test_the_list_names_methods_as_a_report_does(self):
        named = [(library["name"], name) for library in LISTED["libraries"] for name in library.get("unreadable", ())]
        self.assertEqual(len(named), len(set(named)))
        for library, name in named:
            self.assertRegex(name, r"^6[0-9a-f]{6} \S.*\)$", library)

    def test_a_count_goes_from_the_list_to_the_sums(self):
        listed = {"libraries": [{"name": "One", "from": "One 1.0.0", "unreadable": ["9 M()"]}]}
        (self.folder / "program").mkdir()
        for name in ("count.dll", "Diesis.Core.dll", "One.dll"):
            (self.folder / "program" / name).write_bytes(b"1")
        fakes = {"counted_from": lambda root: NOW, "build": lambda lean: self.folder / "program/count.dll", "lay_out": lambda listed, folder, cache, names: {"One": (self.folder / "program/One.dll", folder), "Diesis.Core": (folder / "Diesis.Core/Diesis.Core.dll", folder)}}
        script = """printf 'about\\tcount\\tx %s %s\\t1\\nbegin\\t9 M()\\nRefused\\t9 M()\\t0\\t0\\t%s\\n' $6 $7 "$(case "$report" in *One*) echo code that cannot be read;; *) echo REASON;; esac)" > "$report" """
        with mock.patch.dict(count["count"].__globals__, fakes):
            with self.fake(script.replace("REASON", "a box")):
                found = count["count"](listed, 1, 1, self.folder, None, 2)
            self.assertEqual({row["library"]: (row["part"], row["of"], row["methods"], row["refused"]) for row in found["pieces"]}, {"One": (1, 1, 1, {"other": 1}), "Diesis.Core": (1, 1, 1, {"types": 1})})
            count["fits"](count["TALLY"], json.loads(json.dumps(found)), "it")
            # The same code in the kernel is named nowhere.
            with self.fake(script.replace("REASON", "code that cannot be read")), self.assertRaisesRegex(Unfit, r"(?s)^(?!.*One\.).*Diesis\.Core\.1-of-1: 9 M\(\)"):
                count["count"](listed, 1, 1, self.folder, None, 2)

    def test_a_method_without_an_answer_is_a_fault_and_not_refused(self):
        report = self.folder / "One.1-of-1.tsv"
        for more, said in (("begin\t5 E()\nBroken\t5 E()\t0\t0\tNullReferenceException: no\n", "5 E() NullReferenceException: no"), ("begin\t5 E()\nDied\t5 E()\t0\t0\tthe process ended\n", "5 E() the process ended"),
                           ("begin\t5 E()\n", "5 E() has no answer"), ("begin\t5 E()\nPerhaps\t5 E()\t0\t0\t\n", "5 E()")):
            report.write_text(of(11) + more, encoding="utf-8")
            counted, faults = count["sums"](report, 0, 1)
            self.assertEqual(counted, SUMS | {"methods": 10 if "no answer" in said else 11})
            self.assertEqual(len(faults), 1)
            self.assertIn(said, faults[0])

    def test_a_method_with_two_answers_is_a_fault(self):
        report = self.folder / "One.1-of-1.tsv"
        again, other, start, line = "Model\t0 M()\t0\t0\t\n", "begin\tx E()\n", "a method has not one start and one answer", "it does not say what it is about, or ends in the middle"
        for said, *wrongs in ((start, ANSWERS + again, ANSWERS + "begin\t0 M()\n" + again, ANSWERS + "Model\t5 E()\t0\t0\t\n", ANSWERS + other + again, ANSWERS + other + "begin\ty E()\nModel\ty E()\t0\t0\t\n", ANSWERS + other + "Model\tx E()\n", ANSWERS + ANSWERS),
                              (line, ANSWERS + other.rstrip(), ANSWERS.split("\n", 1)[1], ANSWERS.replace("about\tcount\tx 0 1\t10", ""), "")):
            for wrong in wrongs:
                report.write_text(wrong, encoding="utf-8")
                fault, = count["sums"](report, 0, 1)[1]
                self.assertIn(said, fault, wrong[-60:])

    def fake(self, script):
        """A stand-in for dotnet, whose fourth argument is the report."""
        (self.folder / "dotnet").write_text(f"#!/bin/sh\nreport=$5\n{script}\n", encoding="utf-8")
        (self.folder / "dotnet").chmod(0o755)
        return mock.patch.dict(os.environ, {"PATH": f"{self.folder}{os.pathsep}{os.environ['PATH']}"})

    def ask(self):
        return count["ask"](Path("count.dll"), (Path("One.dll"), Path("net")), self.folder / "One.1-of-1.tsv", 0, 1)

    def test_a_method_that_takes_the_process_with_it_does_not_end_the_count(self):
        first, rest = ANSWERS.split("begin\t5 M()\nGeneric\t5 M()\t0\t0\t\n")
        (self.folder / "first").write_text(f"{first}begin\t5 M()\n", encoding="utf-8")
        (self.folder / "rest").write_text(f"Died\t5 M()\t0\t0\tthe process ended while the method ran\n{rest}", encoding="utf-8")
        with self.fake(f'if [ -e "$report" ]; then cat "{self.folder}/rest" >> "$report"; exit 1; fi; cat "{self.folder}/first" > "$report"; kill -9 $$'):
            counted, faults = self.ask()
        self.assertEqual((counted, len(faults)), (SUMS | {"generic": 0}, 1))
        self.assertIn("5 M() the process ended", faults[0])

    def test_a_program_that_does_not_run_is_asked_only_once(self):
        with self.fake(f'echo x >> "{self.folder}/asked"; echo no such framework >&2; exit 150'), self.assertRaisesRegex(Unfit, "no such framework"):
            self.ask()
        self.assertEqual((self.folder / "asked").read_text(), "x\n")
        # It begins a report, and never gets further.
        with self.fake(f'echo x >> "{self.folder}/asked"; [ $(wc -l < "{self.folder}/asked") -lt 9 ] || exit 0; echo about > "$report"; exit 134'), self.assertRaises(Unfit):
            self.ask()
        self.assertEqual((self.folder / "asked").read_text(), "x\n" * 3)

    def test_an_abnormal_end_is_a_fault_also_when_the_next_process_ends_well(self):
        (self.folder / "all").write_text(ANSWERS, encoding="utf-8")
        with self.fake(f'[ -e "$report" ] && exit 0; cp "{self.folder}/all" "$report"; echo out of memory >&2; exit 134'):
            counted, faults = self.ask()
        self.assertEqual((counted, len(faults)), (SUMS, 1))
        self.assertRegex(faults[0], "One.1-of-1: the program that counts ended with 134: out of memory")

    def test_an_error_of_the_program_is_a_fault(self):
        with self.fake(f'cp "{self.folder}/all" "$report"; echo Stranger was loaded >&2; exit 1'):
            (self.folder / "all").write_text(ANSWERS, encoding="utf-8")
            self.assertIn("Stranger was loaded", self.ask()[1][0])

    def test_each_part_is_there_once(self):
        listed, _ = small()
        good = [piece("One"), piece("Two", 1, 2), piece("Two", 2, 2), piece("Diesis.Core")]
        self.assertEqual(count["together"]([tally(*good[:2]), tally(*good[2:])], listed, NOW)["Two"], {"model": 4, "condition": 2, "generic": 6, "refused": {"calls": 8}})
        for wrong in (good[1:], good[:2] + good[3:], [*good, piece("One")], [*good, piece("Three")], [*good[:2], piece("Two", 2, 3), good[3]], good[:3]):
            with self.assertRaises(Unfit):
                count["together"]([tally(*wrong)], listed, NOW)

    def test_the_answers_of_a_part_are_as_many_as_its_methods(self):
        listed, _ = small()
        good = [piece("One"), piece("Two", 1, 2), piece("Two", 2, 2), piece("Diesis.Core")]
        for i, more in ((0, {"model": 3}), (1, {"generic": 2}), (2, {"refused": {"calls": 4, "types": 1}}), (3, {"condition": 0}), (3, {"methods": 2632})):
            with self.assertRaisesRegex(Unfit, rf"^{good[i]['library']}, part {good[i]['part']}: [\d,]+ methods have an answer, and the part has [\d,]+$"):
                count["together"]([tally(*good[:i], good[i] | more, *good[i + 1:])], listed, NOW)

    def test_a_key_that_is_there_twice_is_refused(self):
        self.assertEqual(count["load"]('{"a": {"b": 1}, "b": [{"b": 2}, {"b": 3}]}'), {"a": {"b": 1}, "b": [{"b": 2}, {"b": 3}]})
        for text in ('{"model": 510, "model": 18}', '{"kernel": {"model": 510, "generic": 1, "model": 510}}', '[{"a": 1, "a": 1}]'):
            with self.assertRaisesRegex(Unfit, "is there twice"):
                count["load"](text)

    def test_all_parts_are_of_what_is_here(self):
        listed, _ = small()
        good = [piece("One"), piece("Two", 1, 2)], [piece("Two", 2, 2), piece("Diesis.Core")]
        for name in NOW:
            with self.assertRaisesRegex(Unfit, name):
                count["together"]([tally(*good[0]), tally(*good[1], **{name: "4.39.0" if name == "lean" else "f" * 40})], listed, NOW)
        for change in (put(["counted from", "lean"], 12345), put(["pieces", 0, "model"], "2"), put(["pieces", 0, "model"], True), put(["pieces", 0, "more"], 1), put(["pieces", 0, "methods"], "10"), put(["pieces", 0, "refused", "new"], 1), put(["pieces"], {}), put(["version"], "1.0.0")):
            wrong = json.loads(json.dumps(tally(*good[0], *good[1])))
            count["together"]([wrong], listed, NOW)
            change(wrong)
            with self.assertRaises(Unfit):
                count["together"]([wrong], listed, NOW)

    def test_a_count_is_added_to_the_history(self):
        new = count["checked"](counted(), small()[1])
        self.assertEqual([(row["version"], row["models"]) for row in new["history"]], [("1.0.0", 5), ("1.1.0", 9)])
        self.assertEqual((new["reasons"]["calls"], new["kernel"], new["libraries"]["Two"]["version"]), (12, {"model": 2, "condition": 1, "generic": 3, "refused": 4}, ".NET 10.0.16"))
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
        row = {"version": "1.0.0", "model": 0, "condition": 0, "generic": 0, "refused": 0}
        for path, value in ((["version"], "1.1.0 <b>"), (["version"], "1.2.0"), (["counted"], "today"), (["more"], 1), (["reasons", "calls"], 11), (["reasons", "calls"], "12"), (["reasons", "new"], 0), (["libraries", "[a](https://example.org)"], row),
                            (["libraries", "One", "version"], "1.0.0 | 9"), (["libraries", "One", "model"], -1), (["libraries", "One", "model"], True), (["libraries", "One", "more"], 1), (["kernel", "lean"], "4.38.0"), (["kernel", "lean"], 12345), (["kernel", "model"], 1.5), (["kernel", "condition"], True),
                            (["counted from", "lean"], "4 | x"), (["counted from", "lean"], 12345), (["counted from", "src"], "main"), (["counted from", "more"], "0" * 40), (["counted from"], None),
                            (["counted"], "2027-01-03"), (["counted"], 20270102), (["history", 1, "date"], "2027-01-01"), (["history", 1, "models"], 10), (["history", 0, "date"], "<i>"), (["history", 0, "date"], "2026-13-01"), (["history", 0, "more"], "text"), (["history"], {}), (["history"], []), (["libraries"], {}), (["kernel", "generic"], -1),
                            (["by hand", "proofs about the kernel", "methods"], "7"), (["by hand", "proofs about the kernel", "date"], "2026-02-30"), (["by hand", "runs beside .NET", "runs", 0, "different"], None), (["by hand", "runs beside .NET", "runs", 0, "dotnet"], 11), (["by hand", "more"], 1)):
            data = json.loads(json.dumps(counted()))
            count["checked"](data)
            put(path, value)(data)
            with self.assertRaises(Unfit, msg=f"{path} {value}"):
                count["checked"](data)
        for path in (["counted from", "src"], ["kernel", "generic"], ["by hand", "sentences"], ["history", 0, "date"]):
            data = json.loads(json.dumps(counted()))
            here = data
            for key in path[:-1]:
                here = here[key]
            del here[path[-1]]
            with self.assertRaises(Unfit, msg=str(path)):
                count["checked"](data)

    def test_what_is_counted_is_told_by_its_state_in_git(self):
        repository(self.folder)
        (self.folder / count["PROJECT"]).write_text("<Version>1.1.0</Version>", encoding="utf-8")
        commit(self.folder)
        data = {"version": "1.1.0", "counted from": count["counted_from"](self.folder)}
        self.assertEqual((set(data["counted from"]), data["counted from"]["lean"]), ({"lean", *count["INPUTS"]}, json.loads((subprocess.run(["bash", str(ROOT / "scripts/check-lean-profiles.sh"), "list"], capture_output=True, text=True).stdout))[-1]))
        (self.folder / "README.md").write_text("words", encoding="utf-8")
        commit(self.folder)
        self.assertEqual(count["due"](self.folder, data), [])
        for name in count["INPUTS"]:
            path = self.folder / name
            path = path / "Code.cs" if path.is_dir() else path
            before = path.read_text(encoding="utf-8") if path.exists() else None
            path.write_text("<Version>1.1.0</Version> and something else", encoding="utf-8")
            with self.assertRaisesRegex(Unfit, f"Commit this first: {name}"):
                count["due"](self.folder, data)
            commit(self.folder)
            self.assertEqual(count["due"](self.folder, data), [f"{name} is another than the one that was counted"])
            if before is None:
                path.unlink()
            else:
                path.write_text(before, encoding="utf-8")
            commit(self.folder)
        self.assertEqual(count["due"](self.folder, data | {"version": "1.0.0"}), ["this is version 1.1.0, and the count is of 1.0.0"])
        self.assertEqual(count["due"](self.folder, data | {"counted from": data["counted from"] | {"lean": "4.1.0"}}), ["the version of Lean is another than the one that was counted"])

    def test_a_file_that_the_build_would_read_has_to_be_in_the_list_of_what_is_counted(self):
        repository(self.folder)
        for name in ("Directory.Build.targets", "proving/Directory.Packages.props", "NuGet.config"):
            (self.folder / name).write_text("<Project />", encoding="utf-8")
            commit(self.folder)
            with self.assertRaisesRegex(Unfit, name):
                count["counted_from"](self.folder)
            (self.folder / name).unlink()
        commit(self.folder)
        count["counted_from"](self.folder)
        (self.folder / "global.json").unlink()
        commit(self.folder)
        with self.assertRaisesRegex(Unfit, "global.json"):
            count["counted_from"](self.folder)

    def test_a_file_that_git_ignores_and_the_compiler_takes_is_refused(self):
        repository(self.folder)
        (self.folder / ".gitignore").write_text("[Bb]in/\n[Oo]bj/\n[Oo]ut/\nartifacts/\n*.user\n*.trx\n", encoding="utf-8")
        commit(self.folder)

        def put_there(name):
            path = self.folder / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("code", encoding="utf-8")
            return path

        now = count["counted_from"](self.folder)
        for name in ("src/Diesis.Core/obj/Made.cs", "src/Diesis.Core/bin/Release/Made.cs", "proving/Diesis.Proving/obj/needs.props", "src/Diesis.Core/out/notes.trx", "out/Elsewhere.cs"):
            put_there(name)
            self.assertEqual(count["counted_from"](self.folder), now, name)
        for name in ("src/Diesis.Core/out/Extra.cs", "src/Diesis.Core/Checks/bin/Extra.cs", "src/Diesis.Core/artifacts/Extra.cs", "src/Diesis.Core/Diesis.Core.csproj.user", "proving/Diesis.Proving/out/\u00fcber.cs", "proving/Diesis.Proving.Agreement/out/Extra.CS"):
            path = put_there(name)
            with self.assertRaisesRegex(Unfit, "git ignores a file that the compiler takes", msg=name):
                count["counted_from"](self.folder)
            path.unlink()
        self.assertEqual(count["counted_from"](self.folder), now)

    def test_the_properties_that_change_the_code_are_given(self):
        # Each property that decides a constant of the compiler, and those that decide one of these.
        decide, files = {"DefineConstants"}, [ROOT / "Directory.Build.props", *(path for folder in ("src", "proving/Diesis.Proving", count["PROGRAM"]) for path in (ROOT / folder).rglob("*.csproj"))]
        rows = [row for path in files for row in re.findall(r'<(\w+)(?: Condition="([^"]*)")?>([^<]*)</', path.read_text(encoding="utf-8"))]
        for _ in range(9):
            decide |= {name for given, condition, value in rows if given in decide for name in re.findall(r"\$\((\w+)\)", condition + value)}
        self.assertLessEqual({"DiesisPlaces", "LeanVersion"}, decide)
        self.assertLessEqual(decide - {"DefineConstants", "LeanVersion"}, set(count["PROPERTIES"]))
        with self.fake(f'echo "$* constants:$DefineConstants$DEFINECONSTANTS." >> "{self.folder}/asked"; [ $1 = build ] || echo /there/count.dll'), mock.patch.dict(os.environ, {"DefineConstants": "A", "DEFINECONSTANTS": "B", "DiesisPlaces": "true"}):
            self.assertEqual(count["build"]("4.38.0"), Path("/there/count.dll"))
        asked = (self.folder / "asked").read_text(encoding="utf-8").splitlines()
        self.assertEqual([line.split()[0] for line in asked], ["build", "msbuild"])
        for line in asked:
            self.assertLessEqual({"-p:LeanVersion=4.38.0", "-p:Configuration=Release", "-p:DiesisPlaces=false", *(f"-p:{name}={value}" for name, value in count["PROPERTIES"].items())}, set(line.split()))
            self.assertTrue(line.endswith("constants:."), line)

    def test_the_workflow_pushes_only_on_the_commit_that_it_counted(self):
        push, = re.findall(r"^ +(git push .*)$", (ROOT / ".github/workflows/publish-count.yml").read_text(encoding="utf-8"), re.M)
        origin, work = self.folder / "origin.git", self.folder / "work"
        work.mkdir()
        subprocess.run(["git", "init", "-q", "--bare", str(origin)], check=True)
        git(work, "init", "-q", "-b", "release/1.0.0")
        git(work, "remote", "add", "origin", str(origin))
        shas = []
        for _ in range(3):
            commit(work)
            shas.append(subprocess.run(["git", "-C", str(work), "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip())
        before, counted, new = shas
        git(work, "reset", "-q", "--hard", counted)
        git(work, "commit", "-q", "--allow-empty", "-m", "somebody else")
        other = subprocess.run(["git", "-C", str(work), "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
        git(work, "reset", "-q", "--hard", new)
        ref = "refs/heads/release/1.0.0"
        for there, is_pushed in ((counted, True), (other, False), (before, False), (None, False)):
            git(work, "push", "-q", "--force", "origin", f"{there}:{ref}") if there else git(origin, "update-ref", "-d", ref)
            run = subprocess.run(["bash", "-c", push], cwd=work, env={**os.environ, "GITHUB_REF": ref, "GITHUB_SHA": counted}, capture_output=True, text=True)
            left = subprocess.run(["git", "-C", str(origin), "for-each-ref", "--format=%(objectname)", ref], check=True, capture_output=True, text=True).stdout.strip()
            self.assertEqual((run.returncode == 0, left), (is_pushed, new if is_pushed else there or ""), run.stderr)

    def test_sources_that_change_during_the_build_are_not_counted(self):
        (self.folder / "program").mkdir()
        for name in ("count.dll", "Diesis.Core.dll"):
            (self.folder / "program" / name).write_bytes(b"1")
        states = iter([NOW, NOW | {"src": "f" * 40}])
        fakes = {"counted_from": lambda root: next(states), "build": lambda lean: self.folder / "program/count.dll", "lay_out": lambda listed, folder, cache, names: {"Diesis.Core": (folder / "Diesis.Core/Diesis.Core.dll", folder)}}
        with mock.patch.dict(count["count"].__globals__, fakes), self.assertRaisesRegex(Unfit, "changed while"):
            count["count"]({"libraries": []}, 1, 1, self.folder, None, 1)

    def test_a_part_of_dotnet_is_read_with_the_runtime_that_the_list_names(self):
        def package(content):
            data = io.BytesIO()
            with zipfile.ZipFile(data, "w") as archive:
                archive.writestr("runtimes/linux-x64/lib/System.Runtime.dll", content)
            return data.getvalue()

        listed = {"dotnet": {"10.0": "Pack 10.0.0", "11.0": "Pack 11.0.0"}, "sha256": {}, "libraries": [{"name": name, "from": source, "file": "runtimes/linux-x64/lib/System.Runtime.dll"} for name, source in (("Old", "Pack 10.0.0"), ("New", "Pack 11.0.0"))]}
        for version in ("10.0.0", "11.0.0"):
            (self.folder / f"pack.{version}.nupkg").write_bytes(package(version))
            listed["sha256"][f"Pack {version}"] = hashlib.sha256(package(version)).hexdigest()
        places = count["lay_out"](listed, self.folder / "out", self.folder, {"Old", "New"})
        for name, version in (("Old", "10.0.0"), ("New", "11.0.0")):
            file, framework = places[name]
            self.assertEqual((file.read_text(), file.parent), (version, framework))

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

    def change(self, name, before, after):
        text = self.read(name)
        self.assertIn(before, text)
        (self.root / name).write_text(text.replace(before, after), encoding="utf-8")

    def release(self, version):
        """Gives the project files a version and commits them."""
        self.change(count["PROJECT"], f"<Version>{count['version_of'](self.root)}<", f"<Version>{version}<")
        if (self.root / ".git").exists():
            commit(self.root)
        else:
            repository(self.root)

    def next_count(self):
        """What a count for the next version could find: one model more."""
        self.release("9.9.9")
        data = copy.deepcopy(DATA)
        row = next(row for row in data["libraries"].values() if row["refused"])
        row["model"], row["refused"] = row["model"] + 1, row["refused"] - 1
        data["reasons"][max(data["reasons"], key=data["reasons"].get)] -= 1
        data.update({"version": "9.9.9", "counted": "2027-02-03", "counted from": count["counted_from"](self.root)})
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
        self.release(DATA["version"])
        run = self.run_script()
        self.assertEqual((run.returncode, run.stdout), (1, ""))
        self.assertIn("has its numbers already", run.stderr)

    def test_a_count_of_other_sources_is_not_taken(self):
        new = self.root / "new.json"
        data = self.next_count()
        # One that says another version than the project files.
        new.write_text(json.dumps(data).replace("9.9.9", "9.9.8"), encoding="utf-8")
        run = self.run_script("--take", str(new))
        self.assertEqual(run.returncode, 1)
        self.assertIn("this is version 9.9.9", run.stderr)
        new.write_text(json.dumps(data), encoding="utf-8")
        self.assertEqual(self.run_script("--take", str(new)).returncode, 0)
        self.assertEqual(self.run_script("--due").stdout, "This was counted.\n")
        (self.root / "src/Code.cs").write_text("a repair", encoding="utf-8")
        commit(self.root)
        self.assertEqual(self.run_script("--due").stdout, "src is another than the one that was counted\n")
        run = self.run_script("--take", str(new))
        self.assertEqual(run.returncode, 1)
        self.assertIn("src is another", run.stderr)

    def test_a_key_that_is_there_twice_in_a_file_ends_everything(self):
        new, text = self.root / "new.json", json.dumps(self.next_count())
        twice = text.replace('"kernel": {"model": ', '"kernel": {"model": 510, "model": ')
        self.assertNotEqual(twice, text)
        new.write_text(twice, encoding="utf-8")
        before = self.read(count["DATA"])
        for arguments in (["--take", str(new)], ["--again", "--tallies", str(new)]):
            run = self.run_script(*arguments)
            self.assertEqual((run.returncode, "model is there twice" in run.stderr), (1, True), run.stderr)
        self.assertEqual(self.read(count["DATA"]), before)
        (self.root / count["DATA"]).write_text(twice, encoding="utf-8")
        for arguments in (["--offline"], ["--due"]):
            run = self.run_script(*arguments)
            self.assertEqual((run.returncode, "model is there twice" in run.stderr), (1, True), run.stderr)
        (self.root / count["DATA"]).write_text(before, encoding="utf-8")
        self.change(count["LIST"], '"dotnet": {', '"dotnet": {}, "dotnet": {')
        self.assertIn("dotnet is there twice", self.run_script("--due").stderr)

    def test_libraries_that_were_taken_out_have_to_be_counted(self):
        new, data = self.root / "new.json", self.next_count()
        new.write_text(json.dumps(data), encoding="utf-8")
        # What the script asks of whoever changes the list.
        (self.root / count["DATA"]).write_text(json.dumps(DATA | {"libraries": {}, "history": []}), encoding="utf-8")
        run = self.run_script("--due")
        self.assertEqual((run.returncode, run.stdout), (0, "no library is counted yet\n"))
        data["history"] = data["history"][-1:]
        new.write_text(json.dumps(data), encoding="utf-8")
        run = self.run_script("--take", str(new), "--data", str(self.root / "next.json"))
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_the_documents_name_the_command_that_counts_a_version_again(self):
        for name in ("CONTRIBUTING.md", count["PAGE"]):
            commands = re.findall(r"`python3 proving/scripts/count-models\.py([^`]*)`", (ROOT / name).read_text(encoding="utf-8"))
            self.assertEqual(commands, [" --again"], name)

    def test_models_under_a_condition_are_not_taken_for_others(self):
        data = counted()
        page = dict(count["in_page"](data, runpy.run_path(str(ROOT / count["DRAW"]))))
        # Of each library and of the kernel: 2 models, 1 under a condition, 3 generic and 4 refused, and the second library has two such parts.
        self.assertIn("- 9 of the methods are generic:", page["the count"])
        self.assertIn("- 3 of the 9 have a model under a condition", page["the count"])
        self.assertIn("1 of the 3 have a model under a condition", page["our own kernel"])
        self.assertIn("| One | 1.0.0 | 10 | 3 | 3 | 43 % |", page["the libraries"])
        self.assertIn("for the 12 methods that are not generic and have no model", page["what stops them"])

    def test_a_number_in_a_sentence_of_a_person_has_to_be_true(self):
        say = lambda text: count["numbers_by_a_person"](count["by_a_person"](text))
        self.assertEqual(say("Version 2.1.1 on .NET 11, [255](https://example.org/9) on 3 May 2027, `int[19]` and Lean 4.38.0 have 1,234, and with a SHA-256 another 56, 7 %."), ["1,234", "56", "7 %"])
        self.assertEqual(say("<!-- the count: written by proving/scripts/count-models.py -->\n17\n<!-- end of the count -->\n18"), ["18"])
        last = DATA["history"][-1]["models"]
        self.assertTrue({f"{last:,}", f"{len(DATA['libraries'])}"} <= count["true_numbers"](DATA))

    def test_words_that_a_person_counted_for_are_true_there_and_for_that_count_only(self):
        last = DATA["history"][-1]
        data = DATA | {"by hand": DATA["by hand"] | {"sentences": [{"version": last["version"], "models": last["models"], "words": "a loss of 987,654 models"}]}}
        sentence = "It is a loss of 987,654 models."
        check = lambda data, *texts: count["check_sentences"](data, {f"page {i}": text for i, text in enumerate(texts)})
        check(data, sentence, "Nothing.")
        for texts in ((sentence, "These 987,654 libraries."), ("Nothing.", "Nothing."), (sentence, sentence), ("It is a gain of 987,654 models.", "")):
            with self.assertRaises(Unfit, msg=str(texts)):
                check(data, *texts)
        # Another count of that version, and nobody knows whether it still holds.
        other = copy.deepcopy(data)
        other["history"][-1]["models"] += 1
        with self.assertRaisesRegex(Unfit, "987,654"):
            check(other, sentence)

    def test_the_picture_has_the_versions_for_which_there_is_room(self):
        draw = runpy.run_path(str(ROOT / count["DRAW"]))
        shown = lambda *versions: [row[0] for row in draw["versions"]({"history": [{"version": version, "date": "2027-01-02", "models": 1} for version in versions]})]
        self.assertEqual(shown("2.0.0", "2.1.0", "2.1.1", "2.2.0"), ["2.0.0", "2.1.1", "2.2.0"])
        self.assertEqual(shown("2.0.0", "2.1.0", "2.1.1", "2.2.0", "2.3.0", "2.4.0", "2.5.0", "3.0.0"), ["2.0.0", "2.3.0", "2.4.0", "2.5.0", "3.0.0"])


if __name__ == "__main__":
    unittest.main()
