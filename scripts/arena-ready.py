#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Checks everything before one of our entries goes to the Lean Kernel Arena, and writes the file that goes there.

  arena-ready.py texts [--write]
        The descriptions in arena/*.yaml, and arena/evidence.md, which says for each of their sentences where that is proved, tested or measured.
        Fails if a sentence has nothing behind it, or if what stands there is not in the repository. --write takes over sentences that were changed.
  arena-ready.py run ENTRY COMMIT --data DATA --work WORK [--steps A,B] [--con-leche FOLDER] [--fast FOLDER] [--largest FILE]...
        ENTRY is diesis or diesis-largo. Everything is done with a fresh clone of COMMIT in WORK, built and run with the lines of its own arena/ENTRY.yaml:
          texts    as above, for this commit
          build    the lines under build
          tests    the lines under run, for every test that the Arena has, small and large (DATA is that of arena-tests.py)
          large    the same lines, for the Arena's wrong tests inside of large right exports (tools/Diesis.LargeFiles). --largest names more such exports
          model    diesis-largo: the Lean model of the assembly that was just built is the one that the proof is about
          proof    diesis-largo: Lean checks that proof (proving/largo/check.sh)
          second   diesis-largo: the proof is written out, and checked again by programs other than Lean: Diesis (--fast names its builds), con-leche and nanoda, which Lean brings along
        A step that has passed is not done again, and tests and large go on where they were cut off. WORK belongs to one commit and one text of the entry, and a result of another one never counts.
        When all have passed, WORK/ENTRY.yaml is the file for the Arena and WORK/ENTRY.md has the numbers for the pull request.
        The exit status is 0 only then."""
import argparse
import collections
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import sys
import threading
import time
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = "arena/evidence.md"
STEPS = {"diesis": ("texts", "build", "tests", "large"), "diesis-largo": ("texts", "build", "tests", "large", "model", "proof", "second")}
# The small export that the large ones are made of, how many copies of it, and which of the wrong tests go in: all, or every so many.
# From 1,048,576 terms on the workers start at once, and from 25.6 million on a file takes every step that Mathlib takes.
LARGE = {"diesis": ((50, 1), (1120, 12)), "diesis-largo": ((50, 12),)}
LARGE_OF = "init-prelude"
WORKERS_FROM = 1 << 20
MODELS = ("Compiled", "Dotnet", "DotnetProofs", "DotnetPatterns", "DotnetDecimal", "DotnetBits")
CLASSES = ("Diesis.Largo.Machine", "Diesis.Rules.Rules", "Diesis.Largo.Acceptance")
THEOREMS = ("Allegro.nobody_accepts_everything", "Allegro.accepted_is_stored", "Allegro.no_accepted_theorem_says_everything")


class Failed(Exception):
    """Why an entry cannot go out."""


# ---- The texts


def entry(text):
    """The fields of an entry. Only what our two files use: a word, a text in quotes, a number, or lines after a bar."""
    fields, lines = {}, text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        i += 1
        if not line.strip() or line.startswith("#"):
            continue
        said = re.fullmatch(r"([a-z]+): ?(.*)", line)
        if said is None or said[1] in fields:
            raise Failed(f"a line of the entry is not understood, or is there twice: {line}")
        value = said[2]
        if value == "|":
            block = []
            while i < len(lines) and (not lines[i].strip() or lines[i].startswith("  ")):
                block.append(lines[i][2:])
                i += 1
            value = "\n".join(block).strip("\n") + "\n"
        fields[said[1]] = value.strip('"') if value.startswith('"') else value
    return fields


def sentences(description):
    """The sentences of a description, without line breaks."""
    found = []
    for paragraph in re.split(r"\n\s*\n", description.strip()):
        found += re.split(r"(?<=[.!?])\s+(?=[\"`*\[A-Z]|\.NET)", " ".join(paragraph.split()))
    return found


def tables(text):
    """For each entry the rows of its table: a sentence, and what is behind it."""
    found, name = {}, None
    for line in text.splitlines():
        if line.startswith("## "):
            name = line[3:].strip()
            found[name] = []
        elif name and line.startswith("| ") and not line.startswith("| The entry says"):
            cells = [cell.strip().replace("\\|", "|") for cell in re.split(r"(?<!\\)\|", line)[1:-1]]
            found[name].append(tuple(cells))
    return found


def unsupported(root, name, rows, description):
    """What is wrong with the table of an entry."""
    said = sentences(description)
    if [row[0] for row in rows] != said:
        for sentence in said:
            if sentence not in [row[0] for row in rows]:
                yield f"{EVIDENCE} has nothing about this sentence of {name}: {sentence}"
        for row in rows:
            if row[0] not in said:
                yield f"{EVIDENCE} has a sentence that {name} no longer says: {row[0]}"
        if sorted(row[0] for row in rows) == sorted(said):
            yield f"{EVIDENCE} has the sentences of {name} in another order"
    for row in rows:
        behind = row[1] if len(row) == 2 else ""
        links = re.findall(r"\[([^\]]+)\]\(([^)#]+)(?:#([^)]*))?\)", behind)
        steps = [step for some in re.findall(r"steps? ((?:`\w+`(?:, | and )?)+)", behind) for step in re.findall(r"\w+(?=`)", some)]
        if not links and not steps:
            yield f"{EVIDENCE}, {name}: nothing is behind '{row[0]}'"
        for step in steps:
            if step not in STEPS[name]:
                yield f"{EVIDENCE}, {name}: there is no step {step}"
        for label, target, place in links:
            path = (root / "arena" / target).resolve()
            if target.startswith("https://"):
                continue
            if not path.exists():
                yield f"{EVIDENCE}, {name}: {target} is not in the repository"
            elif path.is_file():
                inside = path.read_text(encoding="utf-8")
                # The places as GitHub names them.
                places = [re.sub(r"[^\w\- ]", "", line.lstrip("#").strip().lower()).replace(" ", "-") for line in inside.splitlines() if line.startswith("#")]
                if place and place not in places:
                    yield f"{EVIDENCE}, {name}: {target} has no part {place}"
                for word in re.findall(r"`([^`]+)`", label):
                    if word not in inside:
                        yield f"{EVIDENCE}, {name}: {target} has no {word}"
        if re.search(r"@[a-z-]+@", row[0]) and not steps:
            yield f"{EVIDENCE}, {name}: '{row[0]}' has a number, and no step that measures it"


def check_texts(root, names, write=False):
    text = (root / EVIDENCE).read_text(encoding="utf-8")
    found, wrong = tables(text), []
    for name in names:
        fields = entry((root / f"arena/{name}.yaml").read_text(encoding="utf-8"))
        if fields.get("rev") != "@REV@":
            wrong.append(f"arena/{name}.yaml: rev is filled in when the entry is made, and has to be @REV@")
        if write:
            behind = dict(row for row in found.get(name, []) if len(row) == 2)
            rows = "".join(f"| {said.replace('|', chr(92) + '|')} | {behind.get(said, '').replace('|', chr(92) + '|')} |\n" for said in sentences(fields["description"]))
            text = re.sub(rf"(## {re.escape(name)}\n.*?\|---\|---\|\n)(?:\|[^\n]*\n)*", lambda m: m[1] + rows, text, count=1, flags=re.S)
            found = tables(text)
        wrong += unsupported(root, name, found.get(name, []), fields["description"])
    if write:
        (root / EVIDENCE).write_text(text, encoding="utf-8")
    return wrong


# ---- Running


def clean(more=None):
    """The environment as the Arena has it: nothing of ours and nothing for .NET."""
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith(("DIESIS_", "COMPLUS_", "DOTNET_", "MSBUILD", "CORECLR_"))}
    return env | (more or {})


def shell(lines, folder, log, more=None):
    """Runs the lines of an entry, as the Arena does."""
    with log.open("w") as out:
        status = subprocess.run(lines, shell=True, cwd=folder, env=clean(more), stdout=out, stderr=subprocess.STDOUT).returncode
    if status:
        raise Failed(f"exit status {status}: {log}")


def measured(lines, folder, file, log, limit):
    """Runs the checker on a file: exit status, seconds by the clock, seconds of the processors, memory in MB, and instructions if they can be counted."""
    counts = log.with_suffix(".perf")
    # perf as the Arena uses it. The lines of the entry go to the shell as they are.
    counted = ["perf", "stat", "-x,", "-e", "instructions:u", "-o", counts, "--"] if COUNTS else []
    began = time.monotonic()
    with log.open("w") as out:
        process = subprocess.Popen([*counted, "/bin/sh", "-c", lines], cwd=folder, env=clean({"IN": str(file)}), stdout=out, stderr=subprocess.STDOUT, start_new_session=True)
        # A machine that does other work is slower by the clock. So a run may take three times the limit, and the processors' time is looked at, too.
        timer = ThreadPoolExecutor(1)
        waiting = timer.submit(os.wait4, process.pid, 0)
        try:
            _, status, used = waiting.result(3 * limit if limit else None)
        except TimeoutError:
            os.killpg(process.pid, signal.SIGKILL)
            _, status, used = waiting.result()
        timer.shutdown()
    process.returncode = os.waitstatus_to_exitcode(status)
    instructions = None
    if COUNTS and (said := re.search(r"^(\d+),,instructions", counts.read_text() if counts.exists() else "", re.M)):
        instructions = int(said[1])
    counts.unlink(missing_ok=True)
    return dict(exit=process.returncode, seconds=round(time.monotonic() - began, 2), cpu=round(used.ru_utime + used.ru_stime, 2), mb=used.ru_maxrss // 1024, instructions=instructions)


def can_count():
    try:
        return "instructions" in subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", "--", "true"], capture_output=True, text=True, timeout=10).stderr
    except (OSError, subprocess.TimeoutExpired):
        return False


COUNTS = can_count()


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def lines_of(path):
    with path.open("rb") as file:
        return sum(1 for _ in file)


class Run:
    """One entry, at one commit."""

    def __init__(self, name, commit, options):
        self.name, self.options = name, options
        self.commit = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options", commit + "^{commit}"], cwd=options.source, text=True).strip()
        self.work = options.work.resolve() / name
        self.tree = self.work / "src"
        self.log = self.work / "log"
        self.log.mkdir(parents=True, exist_ok=True)
        if not self.tree.exists():
            subprocess.run(["git", "clone", "-q", "--no-checkout", options.source, self.tree], check=True)
            subprocess.run(["git", "-c", "advice.detachedHead=false", "checkout", "-q", self.commit], cwd=self.tree, check=True)
        self.text = (self.tree / f"arena/{name}.yaml").read_text(encoding="utf-8")
        self.fields = entry(self.text)
        self.state = self.work / "ready.json"
        belongs = dict(commit=self.commit, entry=hashlib.sha256(self.text.encode()).hexdigest())
        self.done = json.loads(self.state.read_text()) if self.state.exists() else dict(belongs, steps={})
        if {key: self.done[key] for key in belongs} != belongs:
            raise Failed(f"{self.work} belongs to commit {self.done['commit']}. Take an empty folder for {self.commit}: no number of one commit may be used for another")

    def same(self):
        """The clone is still what the commit says. A build writes beside it and changes nothing in it."""
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.tree, text=True).strip()
        changed = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=self.tree, text=True).strip()
        if head != self.commit or changed:
            raise Failed(f"{self.tree} is not {self.commit} without changes: {changed or head}")

    def step(self, name):
        if self.done["steps"].get(name, {}).get("passed"):
            print(f"{self.name} {name}: passed before", flush=True)
            return
        self.same()
        began = time.monotonic()
        try:
            found = getattr(self, name)()
            self.same()
            found = dict(passed=True, **(found or {}))
        except Failed as why:
            found = dict(passed=False, why=str(why))
        except subprocess.CalledProcessError as why:
            found = dict(passed=False, why=f"{' '.join(map(str, why.cmd))}: exit status {why.returncode}")
        found["minutes"] = round((time.monotonic() - began) / 60, 1)
        self.done["steps"][name] = found
        self.state.write_text(json.dumps(self.done, indent=1))
        print(f"{self.name} {name}: {'passed' if found['passed'] else 'FAILED: ' + found['why']} ({found['minutes']} min)", flush=True)

    def texts(self):
        wrong = check_texts(self.tree, [self.name])
        if wrong:
            raise Failed("; ".join(wrong))

    def build(self):
        shell(self.fields["build"], self.tree, self.log / "build.txt")
        return dict(files=self.built())

    def built(self):
        return {str(path.relative_to(self.tree)): digest(path) for path in sorted((self.tree / "arena-bin").rglob("*")) if path.is_file() and path.suffix in ("", ".dll")}

    def tests(self):
        tool = runpy.run_path(str(self.tree / "scripts/arena-tests.py"))
        tests, missing = tool["sync"](self.options.data.resolve())
        if missing:
            raise Failed(f"tests that are not here: {', '.join(missing)}")
        may_decline = set(json.loads((self.tree / "arena/declined.json").read_text())[self.name])
        lines, out = self.fields["run"], self.log / "tests"
        out.mkdir(exist_ok=True)
        # A run that was cut off goes on where it stopped. What it found counts only for the same build and the same test.
        # A wrong answer stays one, and is not asked for again. Only what ended without an answer runs again, and the result names it.
        built = hashlib.sha256(json.dumps(self.built()).encode()).hexdigest()
        kept, writing = self.work / "tests.jsonl", threading.Lock()
        whole = re.sub(r"[^\n]+\Z", "", kept.read_text() if kept.exists() else "")
        kept.write_text(whole)  # without a last line that was cut off
        before = [row for row in map(json.loads, whole.splitlines()) if row["built"] == built]
        again = collections.defaultdict(list)

        def one(test):
            for row in before:
                if {key: row.get(key) for key in test} != test:
                    continue
                if row["good"] and not row["late"] or row["exit"] in (0, 1) and not row["good"]:
                    return row
                again[test["name"]].append(f"exit {row['exit']} after {row['seconds']} s")
            row = ran(test)
            with writing, kept.open("a") as file:
                file.write(json.dumps(row) + "\n")
            return row

        def ran(test):
            row = dict(test, built=built, **measured(lines, self.tree, test["path"], out / (test["name"].replace("/", "_") + ".txt"), test.get("timeout")))
            limit = test.get("timeout")
            row["late"] = bool(limit) and row["seconds"] > limit and row["cpu"] > limit
            row["good"] = row["exit"] in tool["STATUSES"][test["outcome"]] or (row["exit"] == 2 and test["name"] in may_decline)
            if row["late"] or not row["good"] or "/" not in test["name"]:
                print(f"  {test['name']}: exit {row['exit']}, {row['seconds']} s, {row['cpu']} s of the processors, {row['mb']} MB", flush=True)
            return row

        # The small ones side by side, and each library alone, as the Arena does it.
        with ThreadPoolExecutor(self.options.side_by_side) as pool:
            rows = list(pool.map(one, [t for t in tests if "/" in t["name"]]))
        rows += [one(t) for t in tests if "/" not in t["name"]]
        (self.work / "tests.json").write_text(json.dumps(rows, indent=1))
        wrong = [f"{r['name']} (exit {r['exit']})" for r in rows if not r["good"]] + [f"{r['name']} (over its time)" for r in rows if r["late"]]
        if wrong:
            raise Failed(f"{len(wrong)} of {len(rows)} tests: {', '.join(wrong)}")
        declined = sorted(r["name"] for r in rows if r["exit"] == 2)
        # Where either answer is right, none is right as well.
        named = sorted(r["name"] for r in rows if r["exit"] == 2 and r["outcome"] != "either")
        if set(named) != may_decline:
            raise Failed(f"arena/declined.json names {sorted(may_decline)}, and declined were {named}")
        return dict(tests=len(rows), again=dict(sorted(again.items())), declined=declined, accepted=sum(r["exit"] == 0 for r in rows), rejected=sum(r["exit"] == 1 for r in rows),
                    revision=json.loads((self.options.data / "current.json").read_text())["revision"],
                    libraries={r["name"]: {k: r.get(k) for k in ("seconds", "cpu", "mb", "instructions", "timeout")} for r in rows if "/" not in r["name"]})

    def large(self):
        dotnet = self.tree / ".dotnet/dotnet"
        home = {"DOTNET_ROOT": str(dotnet.parent), "DOTNET_CLI_HOME": str(self.work / "home"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_NOLOGO": "1"}
        folder = self.work / "large"
        folder.mkdir(exist_ok=True)
        with (self.log / "large-build.txt").open("w") as log:
            subprocess.run([dotnet, "build", "tools/Diesis.LargeFiles", "--disable-build-servers", "-c", "Release", "-o", self.work / "tool", "--nologo", "-v:q"],
                           cwd=self.tree, env=clean(home), stdout=log, stderr=subprocess.STDOUT, check=True)
        program = [dotnet, self.work / "tool/Diesis.LargeFiles.dll"]
        current = self.options.data.resolve() / "current.json"
        tests = json.loads(current.read_text())["tests"]
        small = next(t["path"] for t in tests if t["name"] == LARGE_OF)
        # A line defines at most one term.
        longest = max((lines_of(Path(t["path"])), t["name"]) for t in tests if t["outcome"] == "reject")
        if longest[0] > WORKERS_FROM:
            raise Failed(f"{longest[1]} has {longest[0]:,} lines, and the entry says that the wrong exports of the Arena are small")
        found = {}
        for copies, every in [*LARGE[self.name], *((Path(file), 1) for file in self.options.largest)]:
            host = copies if isinstance(copies, Path) else folder / f"copies{copies}.ndjson"
            if not host.exists():
                subprocess.run([*program, "--copies", str(copies), "--of", small, "--to", host], env=clean(home), check=True)
            report = self.work / f"large-{host.stem}.jsonl"
            said = subprocess.run([*program, "--run", self.fields["run"], "--in", self.tree, "--large", host, "--part", f"1/{every}", "--workers", str(self.options.large_side_by_side),
                                   "--scratch", folder, "--report", report, current], env=clean(home), stdout=subprocess.PIPE, text=True)
            print("  " + said.stdout.replace("\n", "\n  ").rstrip(), flush=True)
            (self.log / f"large-{host.stem}.txt").write_text(said.stdout)
            if said.returncode:
                raise Failed(f"{'SOMETHING WRONG IS ACCEPTED' if said.returncode == 1 else 'not every answer is as it has to be'} in {host.name}: {report}")
            rows = [json.loads(line) for line in report.read_text().splitlines()]
            wrong = collections.Counter(row["Test"] for row in rows if row["What"] == "wrong")
            if not wrong or set(wrong.values()) != {3}:
                raise Failed(f"not every test was at all three places of {host.name}")
            found[host.stem] = dict(tests=len(wrong), terms=min(row["Terms"] for row in rows), runs=len(rows))
        return dict(hosts=found, longest=longest)

    def model(self):
        dotnet = self.tree / ".dotnet/dotnet"
        home = {"DOTNET_ROOT": str(dotnet.parent), "DOTNET_CLI_HOME": str(self.work / "home"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_NOLOGO": "1"}
        made = self.work / "model"
        shutil.rmtree(made, ignore_errors=True)
        made.mkdir()
        machine = self.tree / "arena-bin/largo/Diesis.Largo.Machine.dll"
        with (self.log / "model.txt").open("w") as log:
            subprocess.run([dotnet, "build", "proving/Diesis.Proving", "--disable-build-servers", "-c", "Release", "-o", self.work / "proving", "--nologo", "-v:q"],
                           cwd=self.tree, env=clean(home), stdout=log, stderr=subprocess.STDOUT, check=True)
            subprocess.run([dotnet, self.work / "proving/Diesis.Proving.dll", "--model", machine, *CLASSES, "--out", made], env=clean(home), stdout=log, stderr=subprocess.STDOUT, check=True)
        for name in MODELS:
            if (made / f"{name}.lean").read_bytes() != (self.tree / f"proving/largo/Proofs/{name}.lean").read_bytes():
                raise Failed(f"the model of {machine} has another {name}.lean than the one that the proof is about")
        if self.done["steps"]["build"]["files"][str(machine.relative_to(self.tree))] != digest(machine):
            raise Failed(f"{machine} is not the one that was built for the tests")
        return dict(machine=digest(machine), lines=sum(1 for _ in (made / "Compiled.lean").open()))

    def proof(self):
        dotnet = self.tree / ".dotnet"
        home = {"DOTNET_ROOT": str(dotnet), "DOTNET_CLI_HOME": str(self.work / "home"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_NOLOGO": "1", "PATH": f"{dotnet}:{os.environ['PATH']}",
                "LARGO_WORK": str(self.work / "proof")}
        shutil.rmtree(self.work / "proof", ignore_errors=True)
        command = ["bash", "proving/largo/check.sh", "check", *([self.options.con_leche.resolve()] if self.options.con_leche else [])]
        with (self.log / "proof.txt").open("w") as log:
            subprocess.run(command, cwd=self.tree, env=clean(home), stdout=log, stderr=subprocess.STDOUT, check=True)
        if "Lean has checked the proofs about the machine of today" not in (self.log / "proof.txt").read_text():
            raise Failed(f"Lean did not say that the proof is checked: {self.log / 'proof.txt'}")

    def second(self):
        """Lean made the proof and checked it. Here programs that share no code with Lean's kernel read all of it again."""
        proofs, export = self.work / "proof/Proofs", self.work / "stored.ndjson"
        # They come with Lean: the exporter, con-leche and nanoda.
        bin = Path(subprocess.check_output(["elan", "which", "lean"], cwd=proofs, env=clean(), text=True).strip()).parent
        with export.open("w") as out, (self.log / "export.txt").open("w") as log:
            subprocess.run(["lake", "env", bin / "leanexport", "Stored", "--", *THEOREMS], cwd=proofs, env=clean(), stdout=out, stderr=log, check=True)
        # nanoda refuses every axiom that is not named here, and prints what the theorems say.
        config = self.work / "nanoda.json"
        config.write_text(json.dumps(dict(export_file_path=str(export), permitted_axioms=["propext", "Classical.choice", "Quot.sound"], unpermitted_axiom_hard_error=True,
                                          nat_extension=True, string_extension=True, num_threads=4, stack_size_bytes=1 << 30, pp_declars=THEOREMS, pp_to_stdout=True, print_success_message=True)))
        fast = (self.options.fast or self.tree / "arena-bin").resolve()
        checkers = {"Diesis": f"DIESIS_ARENA_BIN='{fast}' exec bash scripts/arena-check.sh \"$IN\"", "con-leche": f"exec '{bin}/con-leche' --jobs=4 \"$IN\"", "nanoda": f"exec '{bin}/nanoda_bin' '{config}'"}
        rows = {}
        for name, lines in checkers.items():
            rows[name] = measured(lines, self.tree, export, self.log / f"second-{name}.txt", None)
            print(f"  {name}: {rows[name]}", flush=True)
        if wrong := [name for name, row in rows.items() if row["exit"]]:
            raise Failed(f"{', '.join(wrong)} did not accept {export}")
        said = (self.log / "second-nanoda.txt").read_text()
        if missing := [name for name in THEOREMS if name not in said]:
            raise Failed(f"{export} does not have {', '.join(missing)}")
        return dict(bytes=export.stat().st_size, checkers=rows)

    def conclude(self):
        """The file for the Arena, with the numbers of this run and no others."""
        steps = self.done["steps"]
        open_steps = [name for name in STEPS[self.name] if not steps.get(name, {}).get("passed")]
        if open_steps:
            print(f"{self.name} at {self.commit} is NOT ready: {', '.join(open_steps)}")
            return 1
        version = ET.parse(self.tree / "src/Diesis.Cli/Diesis.Cli.csproj").find("PropertyGroup/Version").text
        hosts = list(steps["large"]["hosts"].values())
        values = {"REV": self.commit, "VERSION": version, "large-tests": f"{hosts[0]['tests']:,}", "large-terms": f"{hosts[0]['terms'] / 1e6:.1f} million"}
        if len(hosts) > 1:
            values |= {"larger-tests": f"{hosts[1]['tests']:,}", "larger-terms": f"{hosts[1]['terms'] / 1e6:.0f} million"}
        text = re.sub(r"@([A-Za-z-]+)@", lambda m: values[m[1]] if m[1] in values else m[0], self.text)
        if left := re.search(r"@[A-Za-z-]+@", text):
            raise Failed(f"nothing measures {left[0]}")
        (self.work.parent / f"{self.name}.yaml").write_text(text, encoding="utf-8")
        tests = steps["tests"]
        numbers = [f"Commit {self.commit}. All of this was run with a build of this commit by the lines of the entry.", "",
                   f"- {tests['tests']} tests of the Arena at revision {tests['revision'][:8]}: {tests['accepted']} accepted, {tests['rejected']} rejected, "
                   f"{len(tests['declined'])} declined{' (' + ', '.join(tests['declined']) + ')' if tests['declined'] else ''}, all as expected.", ""]
        numbers += [f"- {name} gave no answer at first and ran again: {', '.join(ends)}." for name, ends in tests.get("again", {}).items()] + [""] * bool(tests.get("again"))
        numbers += ["| Library | Instructions | By the clock | Processors | Memory |", "|---|---:|---:|---:|---:|"]
        for name, row in tests["libraries"].items():
            count = f"{row['instructions'] / 1e9:,.2f} billion" if row["instructions"] else "not counted"
            numbers.append(f"| {name} | {count} | {row['seconds']:,.1f} s | {row['cpu']:,.1f} s | {row['mb'] / 1024:.1f} GiB |")
        numbers.append("")
        for host, row in steps["large"]["hosts"].items():
            numbers.append(f"- {row['tests']} wrong tests inside of `{host}`, {row['terms']:,} terms, each at three places: all rejected, and the right part of each accepted ({row['runs']:,} runs).")
        if "second" in steps:
            numbers.append("- The proof, written out and checked again by " + ", ".join(f"{name} ({row['cpu']:,.0f} s)" for name, row in steps["second"]["checkers"].items()) + ".")
        (self.work.parent / f"{self.name}.md").write_text("\n".join(numbers) + "\n", encoding="utf-8")
        print(f"{self.name} at {self.commit} is ready: {self.work.parent / self.name}.yaml")
        return 0


def main(args):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    texts = commands.add_parser("texts")
    texts.add_argument("--write", action="store_true")
    texts.add_argument("--root", type=Path, default=ROOT)
    run = commands.add_parser("run")
    run.add_argument("entry", choices=STEPS)
    run.add_argument("commit")
    run.add_argument("--data", type=Path, required=True)
    run.add_argument("--work", type=Path, required=True)
    run.add_argument("--source", type=Path, default=ROOT, help="the repository to clone (this one)")
    run.add_argument("--steps", type=lambda text: text.split(","), help="only these; the others stay open")
    run.add_argument("--con-leche", type=Path, help="a clone of con-leche at the revision of the proof, which Lean then need not fetch")
    run.add_argument("--fast", type=Path, help="arena-bin of the entry diesis at the same commit, which checks the proof again")
    run.add_argument("--largest", action="append", default=[], help="one more right export for the step large, such as Mathlib's")
    run.add_argument("--side-by-side", type=int, default=6, help="how many small tests at a time")
    run.add_argument("--large-side-by-side", type=int, default=2, help="how many large files at a time")
    options = parser.parse_args(args)
    try:
        if options.command == "texts":
            wrong = check_texts(options.root, STEPS, options.write)
            print("\n".join(wrong) if wrong else "Each sentence of the entries has something behind it.")
            return 1 if wrong else 0
        entry_run = Run(options.entry, options.commit, options)
        for step in options.steps or STEPS[options.entry]:
            if step not in STEPS[options.entry]:
                raise Failed(f"{options.entry} has no step {step}")
            entry_run.step(step)
            if not entry_run.done["steps"][step]["passed"]:
                break
        return entry_run.conclude()
    except Failed as why:
        print(why, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
