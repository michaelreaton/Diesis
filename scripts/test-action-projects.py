#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Runs the GitHub Action of action.yml on small Lean projects and compares how each run ends.

  bash scripts/pack-nuget.sh FEED
  python3 scripts/test-action-projects.py --feed FEED [--work DIR] [--lean VERSION]... [--case NAME]...

The steps, their conditions, inputs and outputs are read from action.yml and run here as the runner
would run them. Steps that use another action (.NET, cache) are passed over: dotnet must be on the
PATH. Lean versions that are missing are installed by elan into ELAN_HOME. Needs PyYAML.
"""
import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
ACTION = yaml.safe_load((ROOT / "action.yml").read_text(encoding="utf-8"))
VERSIONS = ["4.35.0", "4.36.0", "4.37.0", "4.37.1", "4.38.0-rc1"]
PIN = "0" * 64

LAKEFILE = 'name = "demo"\ndefaultTargets = ["Demo"]\n\n[[lean_lib]]\nname = "Demo"\n'
GOOD = """\
def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double; omega

theorem em_double (n : Nat) : double n = 0 ∨ double n ≠ 0 := Classical.em _
"""


def project(basic, root="import Demo.Basic\n", toolchain=None, **files):
    return {"lakefile.toml": LAKEFILE, "Demo.lean": root, "Demo/Basic.lean": basic,
            "lean-toolchain": toolchain, **files}


# Name: files, inputs, the verdict expected, and text that the summary or an annotation must have.
# The first group runs for every Lean version, the second for the last one given.
CASES = {
    "good": (project(GOOD), {}, "accepted", ["propext", "Classical.choice", "from this project"]),
    "sorry": (project(GOOD + "\ntheorem later (n : Nat) : double n < 10 := by\n  sorry\n\n"
                             "theorem uses_later : double 3 < 10 := later 3\n"),
              {}, "refused", ["later is unfinished (sorry)", "file=Demo/Basic.lean,line=8,", "2 theorems rest"]),
    "axiom": (project(GOOD + "\naxiom small (n : Nat) : n < 100\n\ntheorem all_small : 7 < 100 := small 7\n"),
              {}, "refused", ["small is an axiom that is not allowed", "small=", "line=8,"]),
    "tampered": (project(GOOD), {"export": "tampered.ndjson", "theorems": "double_eq"}, "rejected", ["double_eq"]),
    "unsupported": (project(GOOD, toolchain="leanprover/lean4:v4.34.1"), {}, "undecided",
                    ["uses Lean 4.34.1", "4.35.0, 4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1"]),
    "broken": (project(GOOD + "\ntheorem wrong : 1 = 2 := rfl\n"), {}, "undecided", ["does not build"]),
}
MORE = {
    "nightly": (project(GOOD, toolchain="leanprover/lean4:nightly-2026-12-01"), {}, "undecided", ["nightly"]),
    "no-toolchain": ({"lakefile.toml": LAKEFILE, "Demo.lean": ""}, {}, "undecided", ["no lean-toolchain"]),
    "private-sorry": (project("module\npublic theorem fine : 1 = 1 := rfl\nprivate theorem hidden : 1 = 2 := sorry\n"),
                      {}, "refused", ["hidden is unfinished (sorry)"]),
    "sorry-in-definition": (project(GOOD + "\ndef later : Nat := sorry\n"), {}, "refused", ["later is unfinished"]),
    "module": (project("module\n@[expose] public def two := 2\npublic theorem two_eq : two = 2 := rfl\n"), {}, "accepted", []),
    "partial-unsafe": (project(GOOD + "\npartial def loop (n : Nat) : Nat := loop (n + 1)\n"
                                      "unsafe def raw : Nat := 3\nmutual\npartial def a : Nat → Nat := b\n"
                                      "partial def b : Nat → Nat := a\nend\ntheorem l : loop 1 = loop 1 := rfl\n"),
                       {}, "accepted", []),
    "native-decide": (project("set_option trustEvalAsAxioms true in\ntheorem big : 2 ^ 20 = 1048576 := by native_decide\n"), {}, "refused", ["axiom"]),
    "root-only": (project(GOOD), {"modules": "Demo"}, "accepted", []),
    "named": (project(GOOD + "\ntheorem later : 1 = 2 := sorry\n"), {"theorems": "double_eq\nem_double\n"},
              "accepted", ["double_eq", "the 2 named theorems"]),
    "named-missing": (project(GOOD), {"theorems": "double_eq\nno_such\n"}, "refused", ["no_such is not declared"]),
    "named-definition": (project(GOOD), {"theorems": "double"}, "refused", ["is a definition, not a theorem"]),
    "other-statement": (project(GOOD), {"theorems": f"double_eq={PIN}"}, "refused", ["not the expected"]),
    "standard-refused": (project(GOOD), {"allow-axioms": ""}, "refused", ["propext"]),
    "bad-pin": (project(GOOD), {"allow-axioms": "small"}, "undecided", ["small=SHA256"]),
    "bad-module": (project(GOOD), {"modules": "$(touch${IFS}owned) -x"}, "undecided", ["not the name"]),
    "shell-in-input": (project(GOOD), {"theorems": "a\"; touch owned; $(touch owned) `touch owned`\n--json=x"},
                       "undecided", []),
    "no-such-module": (project(GOOD), {"modules": "Demo.Missing"}, "undecided", ["does not build"]),
    "no-theorem": (project("def three := 3\n"), {}, "refused", ["no theorems"]),
    "empty": (project(""), {}, "undecided", ["declare nothing"]),
    "outside": (project(GOOD), {"path": "../.."}, "undecided", ["inside the workspace"]),
    "wrong-version": (project(GOOD), {"version": "0.0.1"}, "undecided", ["could not be installed"]),
    "cut-in-a-line": (project(GOOD), {"export": "cut.ndjson", "theorems": "double_eq"}, "rejected", []),
    "cut-after-a-line": (project(GOOD), {"export": "cut.ndjson", "theorems": "double_eq\nem_double"}, "refused",
                         ["is not declared in the export"]),
    "export-alone": (project(GOOD), {"export": "lakefile.toml"}, "undecided", ["`export` needs `theorems`"]),
    "not-an-export": (project(GOOD), {"export": "lakefile.toml", "theorems": "a"}, "undecided", ["does not begin"]),
    "odd-names": (project("theorem «a|b `c` <b>::error::x» : 1 = 1 := rfl\n"
                          "theorem «x.1 ::warning::» : 1 = 2 := sorry\naxiom «p.q».«7» : False\n"),
                  {}, "refused", ["p.q", "is unfinished"]),
}


def evaluate(text, inputs, steps):
    """The few expressions that action.yml uses: names, 'text', ==, != and ||."""
    def atom(part):
        part = part.strip()
        if part.startswith("'"):
            return part[1:-1]
        where = part.split(".")
        if where[0] == "inputs" and len(where) == 2:
            return inputs[where[1]]
        if where[0] == "steps" and where[2] == "outputs" and len(where) == 4:
            return steps.get(where[1], {}).get(where[3], "")
        raise ValueError(f"unknown expression {part}")

    def expression(body):
        for operator in ("==", "!="):
            if operator in body:
                left, right = map(atom, body.split(operator))
                return (left == right) == (operator == "==")
        return next((v for v in map(atom, body.split("||")) if v), "")

    if text.lstrip().startswith("${{") or "${{" in text:
        return re.sub(r"\$\{\{(.*?)\}\}", lambda m: str(expression(m[1])), text)
    return expression(text)


def outputs_of(path):
    found, lines = {}, path.read_text(encoding="utf-8").split("\n") if path.exists() else []
    at = 0
    while at < len(lines) and lines[at]:
        name, end = lines[at].split("<<", 1)
        close = lines.index(end, at + 1)
        found[name] = "\n".join(lines[at + 1:close])
        at = close + 1
    return found


def run_action(workspace, folder, given, feed, log):
    """Runs the steps of action.yml. Returns the status, the outputs, the summary and seconds by step."""
    inputs = {name: str(spec.get("default", "")) for name, spec in ACTION["inputs"].items()} | given
    folder.mkdir(parents=True)
    steps, seconds, status = {}, {}, 0
    note = folder / "summary.md"
    for number, step in enumerate(ACTION["runs"]["steps"]):
        if "uses" in step or ("if" in step and not evaluate(step["if"], inputs, steps)):
            continue
        # Nothing of the project may reach the text of a shell line.
        assert "${{" not in step["run"], step["name"]
        out = folder / f"output-{number}"
        environment = os.environ | {
            "GITHUB_WORKSPACE": str(workspace), "GITHUB_ACTION_PATH": str(ROOT), "RUNNER_TEMP": str(folder),
            "GITHUB_OUTPUT": str(out), "GITHUB_STEP_SUMMARY": str(note), "DIESIS_ACTION_TEST_SOURCE": str(feed)}
        environment |= {k: evaluate(str(v), inputs, steps) for k, v in step.get("env", {}).items()}
        started = time.monotonic()
        status = subprocess.run(["bash", "--noprofile", "--norc", "-e", "-o", "pipefail", "-c", step["run"]],
                                cwd=workspace, env=environment, stdout=log, stderr=log).returncode
        seconds[step["id"]] = time.monotonic() - started
        steps[step["id"]] = outputs_of(out)
        if status:
            break
    results = {name: evaluate(spec["value"], inputs, steps) for name, spec in ACTION["outputs"].items()}
    return status, results, note.read_text(encoding="utf-8") if note.exists() else "", seconds


def tamper(text):
    """The proof of `em_double` in the place of the proof of `double_eq`."""
    lines = text.split("\n")
    names = {json.loads(l)["str"]["str"]: json.loads(l)["in"] for l in lines
             if l.startswith('{"in":') and '"pre":0,' in l and '"str":{' in l}
    at = {json.loads(l)["thm"]["name"]: i for i, l in enumerate(lines) if l.startswith('{"thm":')}
    good, other = (at[names[n]] for n in ("double_eq", "em_double"))
    record = json.loads(lines[good])
    record["thm"]["value"] = json.loads(lines[other])["thm"]["value"]
    del lines[good]
    # Not before the other proof, so that every term it uses is there.
    lines.insert(max(good, other), json.dumps(record, separators=(",", ":"), ensure_ascii=False))
    return "\n".join(lines)


def one(version, name, case, base, feed):
    files, inputs, verdict, words = case
    folder = base / f"{version}-{name}"
    workspace = folder / "workspace"
    for path, text in files.items():
        target = workspace / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text if text is not None else f"leanprover/lean4:v{version}\n", encoding="utf-8")
    with open(folder / "log", "w", encoding="utf-8") as log:
        if inputs.get("export", "").endswith(".ndjson"):
            _, made, _, _ = run_action(workspace, folder / "first", {}, feed, log)
            if not made["export"]:
                return version, name, "", 1, {}, ["the project itself could not be exported"]
            export = Path(made["export"]).read_text(encoding="utf-8")
            last = export.rindex('\n{"thm":') + 1
            changed = tamper(export) if name == "tampered" else export[:last + 20 * (name == "cut-in-a-line")]
            (workspace / inputs["export"]).write_text(changed, encoding="utf-8")
            log.flush()
            log.seek(0)
            log.truncate()
        status, results, note, seconds = run_action(workspace, folder / "run", inputs, feed, log)
    said = note + (folder / "log").read_text(encoding="utf-8", errors="replace")
    wrong = [] if results["verdict"] == verdict else [f"verdict {results['verdict'] or 'missing'}, not {verdict}"]
    if (status == 0) != (verdict == "accepted"):
        wrong.append(f"exit status {status}")
    wrong += [f"does not say '{w}'" for w in words if w not in said]
    if not note:
        wrong.append("no summary")
    if verdict != "accepted" and "::error " not in said:
        wrong.append("no annotation")
    if any(p.name == "owned" for p in folder.rglob("*")):
        wrong.append("an input was run as a command")
    return version, name, results["verdict"], status, seconds, wrong


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--feed", type=Path, required=True)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--lean", action="append")
    parser.add_argument("--case", action="append")
    parser.add_argument("--at-once", type=int, default=4)
    options = parser.parse_args()
    base = Path(tempfile.mkdtemp(prefix="action-", dir=options.work))
    versions = options.lean or VERSIONS
    jobs = [(v, n, c) for n, c in CASES.items() for v in versions]
    jobs += [(versions[-1], n, c) for n, c in MORE.items()]
    jobs = [j for j in jobs if not options.case or j[1] in options.case]
    failed = 0
    with concurrent.futures.ThreadPoolExecutor(options.at_once) as pool:
        for result in pool.map(lambda j: one(*j, base, options.feed.resolve()), jobs):
            version, name, verdict, status, seconds, wrong = result
            failed += bool(wrong)
            times = " ".join(f"{k} {v:.1f}" for k, v in seconds.items())
            print(f"{'WRONG' if wrong else 'ok':5} {version:10} {name:20} {verdict:10} exit {status}  {times}"
                  + "".join(f"\n      {w}" for w in wrong), flush=True)
    print(f"{len(jobs) - failed} of {len(jobs)} runs ended as they should. Files: {base}")
    return 1 if failed or not jobs else 0


if __name__ == "__main__":
    sys.exit(main())
