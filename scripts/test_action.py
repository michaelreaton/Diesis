# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Run with python3 -B scripts/test_action.py. Needs neither Lean nor .NET.

scripts/test-action-projects.py runs the whole action on real projects."""

import contextlib
import copy
import io
import json
import os
from pathlib import Path
import re
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
tool = runpy.run_path(str(ROOT / "action/diesis_action.py"))
NoVerdict = tool["NoVerdict"]

ACCEPTED = {
    "schema": "diesis-gate-report-1", "verdict": "accepted", "exitCode": 0, "reason": "accepted",
    "policyJudged": True, "kernel": "diesis", "failures": [], "export": {"lean": "4.37.1", "sha256": "0"},
    "declarations": {"total": 3, "checked": 2, "assumedAxiomsChecked": 1, "admittedFromManifest": 0,
                     "failed": 0, "declined": 0, "notReached": 0},
    "targets": [{"name": "t", "kind": "theorem", "passed": True, "axioms": ["propext"], "failures": []},
                {"name": "propext", "kind": "axiom", "passed": True, "axioms": ["propext"], "failures": []}],
}
EXPORT = """\
{"meta":{"lean":{"version":"4.37.1"}}}
{"in":1,"str":{"pre":0,"str":"propext"}}
{"in":2,"str":{"pre":0,"str":"a.b"}}
{"in":3,"num":{"i":7,"pre":2}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
"""


class ActionTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)

    def check(self, status, report, export=EXPORT, **inputs):
        """Runs the last step with a checker that writes `report` and ends with `status`."""
        (self.work / "tool").mkdir(exist_ok=True)
        (self.work / "export.ndjson").write_text(export, encoding="utf-8")
        (self.work / "given.json").write_text(report if isinstance(report, str) else json.dumps(report), encoding="utf-8")
        program = self.work / "tool/diesis-4.37.1"
        copy_report = "" if report is None else 'cp given.json "$4"\n'
        program.write_text(f'#!/bin/bash\n{copy_report}printf "%s\\n" "$@" > arguments\nexit {status}\n', encoding="utf-8")
        program.chmod(0o700)
        out, note = self.work / "outputs", self.work / "note"
        for file in (out, note):
            file.write_text("")
        environment = {"PATH": os.environ["PATH"], "DIESIS_WORK": str(self.work), "DIESIS_LEAN": "4.37.1",
                       "GITHUB_OUTPUT": str(out), "GITHUB_STEP_SUMMARY": str(note),
                       "DIESIS_INPUT_ALLOW_AXIOMS": "propext"} | inputs
        with patch.dict(os.environ, environment, clear=True), contextlib.redirect_stdout(io.StringIO()):
            end = tool["main"](["check"])
        verdict = re.search(r"^verdict<<(\S+)\n(.*)\n\1$", out.read_text(encoding="utf-8"), re.M)[2]
        self.assertEqual(end == 0, verdict == "accepted")
        return verdict, note.read_text(encoding="utf-8")

    def test_a_complete_accepted_report_is_accepted(self):
        verdict, note = self.check(0, ACCEPTED)
        self.assertEqual(verdict, "accepted")
        self.assertIn("Accepted", note)
        arguments = (self.work / "arguments").read_text().split("\n")
        self.assertIn("--all-theorems", arguments)
        self.assertIn("propext=axiom", arguments)

    def test_status_0_is_not_enough(self):
        def changed(*path, to):
            report = copy.deepcopy(ACCEPTED)
            at = report
            for key in path[:-1]:
                at = at[key]
            at[path[-1]] = to
            return report

        doubtful = {
            "no report": None, "not JSON": "{", "a list": "[]", "empty": {},
            "schema": changed("schema", to="other"), "verdict": changed("verdict", to="rejected"),
            "exit code": changed("exitCode", to=1), "policy": changed("policyJudged", to=False),
            "failures": changed("failures", to=["x"]), "Lean": changed("export", "lean", to="4.36.0"),
            "target": changed("targets", 0, "passed", to=False), "no targets": changed("targets", to=[]),
            "axiom not judged": changed("targets", to=ACCEPTED["targets"][:1]),
            "nothing": changed("declarations", "total", to=0),
            "axioms": changed("declarations", "assumedAxiomsChecked", to=2),
            **{k: changed("declarations", k, to=1) for k in ("failed", "declined", "notReached", "admittedFromManifest")},
        }
        for what, report in doubtful.items():
            with self.subTest(what):
                self.assertEqual(self.check(0, report)[0], "undecided")

    def test_a_missing_theorem_is_not_accepted(self):
        self.assertEqual(self.check(0, ACCEPTED, DIESIS_INPUT_THEOREMS="u")[0], "undecided")
        own = [{"name": n, "kind": "theorem", "module": "M", "line": 1, "axioms": []} for n in "tu"]
        (self.work / "declarations").write_text("\n".join(map(json.dumps, [{"declarations": 2}, *own])))
        self.assertEqual(self.check(0, ACCEPTED)[0], "undecided")

    def test_every_other_status_is_a_failure(self):
        def ended(status, verdict, reason=""):
            return ACCEPTED | {"exitCode": status, "verdict": verdict, "reason": reason, "policyJudged": status == 3}
        for status, verdict in ((1, "rejected"), (2, "undecided"), (3, "refused")):
            self.assertEqual(self.check(status, ended(status, "x"))[0], verdict)
            # A report left by something else does not explain this status.
            self.assertEqual(self.check(status, ACCEPTED)[0], "undecided")
        for status in (64, 66, 70, 75, 127, 134, 137):
            self.assertEqual(self.check(status, ACCEPTED)[0], "undecided")
        self.assertIn("out of memory", self.check(75, None)[1])

    def test_the_check_uses_the_processors_and_leaves_memory(self):
        gb = 10**9
        for size, processors, memory, expected in (
                (gb // 100, 4, 16 * gb, 4), (gb // 100, 64, 256 * gb, 8), (gb // 100, 1, 16 * gb, 1),
                (gb // 2, 2, 7 * gb, 2), (gb // 2, 4, 5 * gb, 3), (2 * gb, 4, 7 * gb, 1), (2 * gb, 4, 16 * gb, 4),
                (gb // 100, 4, 0, 1)):
            self.assertEqual(tool["workers"](size, processors, memory), expected)
        processors, memory = tool["machine"]()
        self.assertGreaterEqual(processors, 1)
        self.assertGreaterEqual(memory, 0)

    def test_a_check_that_runs_out_of_memory_is_made_again_on_one_thread(self):
        with patch.dict(tool["check"].__globals__, machine=lambda: (4, 16 * 10**9)):
            self.check(0, ACCEPTED)
            self.assertIn("--jobs\n4\n", (self.work / "arguments").read_text())
            for status, last in ((75, 1), (137, 1), (0, 4), (1, 4), (70, 4)):
                self.check(status, ACCEPTED)
                self.assertIn(f"--jobs\n{last}\n", (self.work / "arguments").read_text())
            # The second run decides, and a report that the first one left is gone.
            self.assertEqual(self.check('$(( $(tail -n +6 arguments | head -n 1) == 1 ? 0 : 75 ))', ACCEPTED)[0], "accepted")
            self.assertEqual(self.check('$(rm -f "$4"; echo 0)', ACCEPTED)[0], "undecided")

    def test_an_export_cut_short_does_not_stop_the_check(self):
        for export in ("", "x", EXPORT[:-20], EXPORT.replace('"in":1,', '"in":9,')):
            with self.subTest(export[-30:]):
                self.assertEqual(self.check(0, ACCEPTED, export)[0], "undecided")

    def test_names_of_axioms_are_read_as_the_checker_writes_them(self):
        path = self.work / "e"
        path.write_text(EXPORT + EXPORT.splitlines()[-1].replace('"name":1', '"name":3') + "\n", encoding="utf-8")
        self.assertEqual(tool["axioms_in"](path), ["propext", "«a.b».7"])

    def test_versions_without_a_checker_are_named(self):
        for text in ("leanprover/lean4:v4.34.1", "stable", "leanprover/lean4:nightly-2026-12-01", "",
                     "someone/lean4:v4.37.1", "leanprover/lean4:v4.37.10", "leanprover/lean4:v4.37.1\nx"):
            (self.work / "lean-toolchain").write_text(text)
            with patch.dict(os.environ, {"GITHUB_WORKSPACE": str(self.work)}), self.subTest(text):
                with self.assertRaisesRegex(NoVerdict, "4.35.0, 4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1"):
                    tool["version_of_toolchain"](self.work)
        for text in ("leanprover/lean4:v4.37.1\n", "leanprover/lean4:4.37.1", "v4.37.1", "4.37.1"):
            (self.work / "lean-toolchain").write_text(text)
            self.assertEqual(tool["version_of_toolchain"](self.work), "4.37.1")

    def test_the_versions_are_those_of_the_builds(self):
        profiles = re.search(r"Choose (.*)\.\"", (ROOT / "Directory.Build.props").read_text(encoding="utf-8-sig"))[1]
        self.assertEqual({"4.35.0", *re.split(", | or ", profiles)}, set(tool["CHECKERS"]))
        self.assertRegex(tool["released_version"](), r"^\d+\.\d+\.\d+$")

    def test_an_output_or_annotation_cannot_start_another(self):
        out = self.work / "outputs"
        with patch.dict(os.environ, {"GITHUB_OUTPUT": str(out)}):
            tool["output"]("axioms", "x\nEOF\nverdict=accepted")
        first, *_, last, _ = out.read_text().split("\n")
        self.assertEqual(first, f"axioms<<{last}")
        with contextlib.redirect_stdout(io.StringIO()) as said:
            tool["annotate"]("a\n::warning::b", "t,line=3::x", "f:g,h", 4)
        self.assertEqual(said.getvalue(), "::error file=f%3Ag%2Ch,line=4,title=t%2Cline=3%3A%3Ax::a%0A::warning::b\n")
        self.assertEqual(tool["code"]("a|b\n`<b>"), "<code>a&#124;b &#96;&lt;b&gt;</code>")

    def test_the_action_file_keeps_its_promises(self):
        text = (ROOT / "action.yml").read_text(encoding="utf-8")
        for line in text.splitlines():
            if re.match(r"\s*(- )?uses:", line):
                self.assertRegex(line, r"uses: actions/[a-z-]+@[0-9a-f]{40} # v\d+\.\d+\.\d+$")
            if re.match(r"\s*(- )?run:", line):
                self.assertRegex(line, r'run: python3 -I "\$GITHUB_ACTION_PATH/action/diesis_action\.py" [a-z]+$')
        self.assertNotIn("secrets.", text)
        self.assertNotIn("github.token", text)


if __name__ == "__main__":
    unittest.main()
