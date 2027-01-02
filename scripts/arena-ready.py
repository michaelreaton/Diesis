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
          second   diesis-largo: the proof is written out, and checked again by programs other than Lean: con-leche and nanoda, which Lean brings along, and Diesis.
                   --fast is the folder of the entry diesis for the same commit, if it is not WORK/diesis
        A step that has passed is not done again, and tests and large go on where they were cut off. That is only so as long as all is what it was. Before and after each step,
        and before the entry is written, everything in the clone has to be what the build left there, to the last byte, and the tests of the Arena the ones of the first step.
        When all have passed, WORK/ENTRY.yaml is the file for the Arena and WORK/ENTRY.md has the numbers for the pull request.
        The exit status is 0 only then. Files of an earlier time are taken away at the beginning."""
import argparse
import collections
from concurrent.futures import ThreadPoolExecutor
import contextlib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import threading
import time
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = "arena/evidence.md"
STEPS = {"diesis": ("texts", "build", "tests", "large"), "diesis-largo": ("texts", "build", "tests", "large", "model", "proof", "second")}
# The small export that the large ones are made of, how many copies of it, which of the wrong tests go in (all, or every so many), and how many terms it has to have more than.
# With more than 1,048,576 terms the workers start at once, and from 25.6 million on a file takes every step that Mathlib takes.
WORKERS_FROM = 1 << 20
LARGE = {"diesis": ((50, 1, WORKERS_FROM), (1120, 24, 25_600_000)), "diesis-largo": ((50, 12, WORKERS_FROM),)}
LARGE_OF = "init-prelude"
PLACES = ("beginning", "middle", "end")
MODELS = ("Compiled", "Dotnet", "DotnetProofs", "DotnetPatterns", "DotnetDecimal", "DotnetBits")
DECLARATIONS = tuple(f'{{"{kind}":'.encode() for kind in ("axiom", "def", "thm", "opaque", "quot", "inductive"))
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


# What the programs get of our own environment. The others stay out, because the build takes any variable for a property of its projects, and .NET and the checker read some as well.
KEPT = ("PATH", "HOME", "USER", "LOGNAME", "LANG", "TZ", "TMPDIR", "SSL_CERT_FILE", "SSL_CERT_DIR", "NIX_SSL_CERT_FILE", "HTTP_PROXY", "HTTPS_PROXY", "NO_PROXY", "XDG_RUNTIME_DIR")
# The build would read these in a folder above the clone as well.
ABOVE = ("global.json", "nuget.config", "directory.build.props", "directory.build.targets", "directory.build.rsp", "directory.packages.props", ".editorconfig")


def clean(more=None):
    """The environment as the Arena has it: nothing of ours."""
    return {k: v for k, v in os.environ.items() if k.upper() in KEPT} | (more or {})


def git(*command, at):
    return subprocess.check_output(["git", *command], cwd=at, env=clean({"GIT_NO_REPLACE_OBJECTS": "1"}), text=True, errors="surrogateescape")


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


def files_in(folder):
    """Every file in a folder, and every link."""
    for top, folders, names in os.walk(folder):
        yield from (os.path.join(top, name) for name in names)
        yield from (os.path.join(top, name) for name in folders if os.path.islink(os.path.join(top, name)))


def contents(folder, without=".git"):
    """A line for each file in a folder: its name, who may run it, where it leads if it is a link, and the hash of what is in it. Two folders with the same lines are the same."""
    def line(path):
        kind = os.lstat(path).st_mode
        leads = f" -> {os.readlink(path)}" if stat.S_ISLNK(kind) else ""
        return f"{os.path.relpath(path, folder)}{leads} {stat.S_IMODE(kind):o} {digest(Path(path)) if os.path.isfile(path) else 'no file'}"

    inside = os.path.join(folder, without) + os.sep
    with ThreadPoolExecutor(8) as pool:
        return "\n".join(pool.map(line, sorted(path for path in files_in(folder) if not path.startswith(inside)))).encode(errors="surrogateescape").decode(errors="backslashreplace")


def sha(said):
    return hashlib.sha256((said if isinstance(said, str) else json.dumps(said, sort_keys=True)).encode()).hexdigest()


def write(path, text):
    """A file has its name only when all of it is written."""
    unfinished = path.with_name(path.name + ".unfinished")
    unfinished.write_text(text, encoding="utf-8")
    unfinished.replace(path)


class Run:
    """One entry, at one commit."""

    def __init__(self, name, commit, options):
        self.name, self.options = name, options
        self.commit = git("rev-parse", "--verify", "--end-of-options", commit + "^{commit}", at=options.source).strip()
        # Another version of this script could ask for less, or for something that the entry does not say.
        if git("show", f"{self.commit}:scripts/arena-ready.py", at=options.source) != Path(__file__).read_text(encoding="utf-8"):
            raise Failed(f"{__file__} is not the one of {self.commit}. An entry is checked by the script of its own commit")
        top = options.work.resolve()
        self.work, self.ready = top / name, [top / f"{name}.{kind}" for kind in ("yaml", "md")]
        self.tree, self.log, self.state, self.list = self.work / "src", self.work / "log", self.work / "ready.json", self.work / "arena.json"
        if self.work.exists() and not self.state.exists() and any(path.name != "lock" for path in self.work.iterdir()):
            raise Failed(f"{self.work} has files and no results. Take an empty folder")
        for folder in self.work.parents:
            if folder.is_dir() and (read := [path.name for path in folder.iterdir() if path.name.lower() in ABOVE]):
                raise Failed(f"the build would read {read[0]} in {folder}, and the Arena does not have it")
        self.log.mkdir(parents=True, exist_ok=True)
        self.lock = (self.work / "lock").open("w")
        try:
            fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            self.lock.close()
            raise Failed(f"another run is at work in {self.work}") from None
        try:
            # What an earlier time left must not look like the result of this one.
            for path in self.ready:
                path.unlink(missing_ok=True)
            self.done = json.loads(self.state.read_text()) if self.state.exists() else dict(commit=self.commit, steps={}, largest={})
            if self.done["commit"] != self.commit:
                raise Failed(f"{self.work} belongs to commit {self.done['commit']}. Take an empty folder for {self.commit}: no number of one commit may be used for another")
            self.state.write_text(json.dumps(self.done, indent=1))
            self.hosts_are_there()
            if not self.passed("build"):
                # What a build that failed has left is nothing to build on.
                self.done["steps"] = {}
                self.clone(self.tree)
            self.text = git("show", f"{self.commit}:arena/{name}.yaml", at=self.tree)
            self.fields = entry(self.text)
            self.seen = False  # whether the Arena was asked since the last step
        except BaseException:
            self.close()
            raise

    def close(self):
        self.lock.close()

    def passed(self, name):
        return bool(self.done["steps"].get(name, {}).get("passed"))

    def save(self):
        write(self.state, json.dumps(self.done, indent=1))

    def clone(self, to):
        shutil.rmtree(to, ignore_errors=True)
        subprocess.run(["git", "clone", "-q", "--no-checkout", self.options.source, to], env=clean(), check=True)
        subprocess.run(["git", "-c", "advice.detachedHead=false", "checkout", "-q", self.commit], cwd=to, env=clean(), check=True)
        self.is_commit(to, "--untracked-files=all", "--ignored")
        return to

    def is_commit(self, tree, *others):
        """What git knows in this folder is what the commit says. It reads all of it, whatever sizes and times say."""
        git("read-tree", "HEAD", at=tree)
        head, changed = git("rev-parse", "HEAD", at=tree).strip(), git("status", "--porcelain", *(others or ["--untracked-files=no"]), at=tree).strip()
        if head != self.commit or changed:
            raise Failed(f"{tree} is not {self.commit} without changes: {changed or head}")

    def hosts_are_there(self):
        """A large file that was chosen once stays chosen. If something wrong was accepted in it, leaving it out is no repair."""
        chosen = self.done["largest"]
        for file in self.options.largest:
            chosen.setdefault(str(file.resolve()), dict(every=self.options.largest_every, contents=None))
        stems = [Path(name).stem for name in chosen] + [f"copies{copies}" for copies, *_ in LARGE[self.name]]
        if len(set(stems)) != len(stems):
            raise Failed(f"two of the large files have the same name: {', '.join(stems)}")
        for name, host in chosen.items():
            if not Path(name).is_file():
                raise Failed(f"the large file {name} is not there")
            if (now := digest(Path(name))) != (host["contents"] or now):
                raise Failed(f"{name} is another file than the one that was chosen at first")
            host["contents"] = now
        self.save()

    def same(self):
        """Nothing in the clone is another than the build left it: programs, libraries, .NET, scripts and sources."""
        if not self.passed("build"):
            return self.is_commit(self.tree, "--untracked-files=all", "--ignored")
        found, left = contents(self.tree), (self.work / "built.txt").read_text(encoding="utf-8")
        if sha(left) != self.done["steps"]["build"]["clone"]:
            raise Failed(f"{self.work / 'built.txt'} is not the list that the build made")
        if found != left:
            other = sorted(set(found.split("\n")) ^ set(left.split("\n")))
            raise Failed(f"{self.tree} is not without changes what the build of {self.commit} left: {', '.join(sorted({line.rsplit(' ', 2)[0] for line in other})[:5])}")
        self.marks = self.of_programs()

    def of_programs(self):
        """Sizes and times of all that runs. Looking at them takes no time, so this can be done after each run."""
        return [(path, said.st_ino, said.st_size, said.st_mtime_ns, said.st_ctime_ns)
                for folder in ("arena-bin", ".dotnet", "scripts") for path in sorted(files_in(self.tree / folder)) for said in [os.lstat(path)]]

    def arena(self):
        """The tests of the Arena, with its revision. All steps take the list of the first time. If the Arena has other tests now, nothing here is ready for it."""
        if not self.seen:
            found = runpy.run_path(str(self.tree / "scripts/arena-tests.py"))["sync"](self.options.data.resolve())
            if found["missing"]:
                raise Failed(f"tests that are not here: {', '.join(found['missing'])}")
            names, outcomes = [test["name"] for test in found["tests"]], {test["outcome"] for test in found["tests"]}
            if len(set(names)) != len(names) or not {"accept", "reject"} <= outcomes:
                raise Failed("the list of the tests has a name twice, or only one kind of test")
            if "arena" not in self.done:
                write(self.list, json.dumps(found, indent=1))
                self.done["arena"] = digest(self.list)
                self.save()
            if digest(self.list) != self.done["arena"]:
                raise Failed(f"{self.list} is not the list of the first time")
            of = lambda tests: {test["name"]: [test["outcome"], test["sha256"], test.get("timeout")] for test in tests}
            before, now = of(json.loads(self.list.read_text())["tests"]), of(found["tests"])
            if other := sorted(name for name in before | now if before.get(name) != now.get(name)):
                raise Failed(f"the Arena has other tests than at the first step: {', '.join(other)}. Take an empty folder")
            self.seen = True
        return json.loads(self.list.read_text())

    def belongs(self, name):
        """What the result of a step is a result about. It counts as long as this stays."""
        steps, of = self.done["steps"], dict(commit=self.commit)
        if name not in ("texts", "build"):
            of["clone"] = steps["build"]["clone"]
        if name in ("tests", "large"):
            of["arena"] = self.done["arena"]
        if name == "large":
            of["hosts"] = [*map(list, LARGE[self.name]), self.done["largest"]]
        if name == "second":
            of["proof"] = steps["proof"]["files"]
        return json.loads(json.dumps(of))

    def step(self, name):
        began = time.monotonic()
        try:
            needs = [other for other in {"texts": (), "build": (), "second": ("build", "proof")}.get(name, ("build",)) if not self.passed(other)]
            if needs:
                raise Failed(f"this needs the step {' and '.join(needs)}")
            self.same()
            if name in ("tests", "large"):
                self.arena()
            if self.passed(name) and self.done["steps"][name]["of"] == self.belongs(name):
                print(f"{self.name} {name}: passed before", flush=True)
                return True
            found = getattr(self, name)() or {}
            self.seen = False  # that may have taken hours, so the Arena is asked again before the next step and at the end
            if name != "build":
                self.same()
                found["of"] = self.belongs(name)
            else:
                found["of"] = dict(commit=self.commit)
            found = dict(passed=True, **found)
        except Failed as why:
            found = dict(passed=False, why=str(why))
        except subprocess.CalledProcessError as why:
            found = dict(passed=False, why=f"{' '.join(map(str, why.cmd))}: exit status {why.returncode}")
        found["minutes"] = round((time.monotonic() - began) / 60, 1)
        # What was found when the clone was still right is no less right because it was changed since. It counts again when that is put back.
        if found["passed"] or not self.passed(name):
            self.done["steps"][name] = found
            self.save()
        print(f"{self.name} {name}: {'passed' if found['passed'] else 'FAILED: ' + found['why']} ({found['minutes']} min)", flush=True)
        return found["passed"]

    def texts(self):
        wrong = check_texts(self.tree, [self.name])
        if wrong:
            raise Failed("; ".join(wrong))

    def build(self):
        shell(self.fields["build"], self.tree, self.log / "build.txt")
        self.is_commit(self.tree)
        left = contents(self.tree)
        write(self.work / "built.txt", left)
        return dict(clone=sha(left))

    def tests(self):
        tool, arena = runpy.run_path(str(self.tree / "scripts/arena-tests.py")), self.arena()
        tests = arena["tests"]
        may_decline = set(json.loads((self.tree / "arena/declined.json").read_text())[self.name])
        lines, out = self.fields["run"], self.log / "tests"
        out.mkdir(exist_ok=True)
        # A run that was cut off goes on where it stopped. What it found counts only for the same build and the same test.
        # A wrong answer stays one, and is not asked for again. Only what ended without an answer runs again, and the result names it.
        built = self.done["steps"]["build"]["clone"]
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
            file = Path(test["path"])
            mark = lambda: (said := file.stat()) and (said.st_ino, said.st_size, said.st_mtime_ns, said.st_ctime_ns)
            first = mark()
            if digest(file) != test["sha256"]:
                raise Failed(f"{file} is not the test {test['name']} of the Arena")
            row = dict(test, built=built, **measured(lines, self.tree, file, out / (test["name"].replace("/", "_") + ".txt"), test.get("timeout")))
            if mark() != first or self.of_programs() != self.marks:
                raise Failed(f"the checker or {file} was changed while it ran")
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
        write(self.work / "tests.json", json.dumps(rows, indent=1))
        wrong = [f"{r['name']} (exit {r['exit']})" for r in rows if not r["good"]] + [f"{r['name']} (over its time)" for r in rows if r["late"]]
        if wrong:
            raise Failed(f"{len(wrong)} of {len(rows)} tests: {', '.join(wrong)}")
        declined = sorted(r["name"] for r in rows if r["exit"] == 2)
        # Where either answer is right, none is right as well.
        named = sorted(r["name"] for r in rows if r["exit"] == 2 and r["outcome"] != "either")
        if set(named) != may_decline:
            raise Failed(f"arena/declined.json names {sorted(may_decline)}, and declined were {named}")
        slow = {r["name"]: [r["seconds"], r["cpu"], r["timeout"]] for r in rows if r.get("timeout") and r["seconds"] > r["timeout"]}
        return dict(tests=len(rows), again=dict(sorted(again.items())), slow=slow, declined=declined, accepted=sum(r["exit"] == 0 for r in rows), rejected=sum(r["exit"] == 1 for r in rows),
                    revision=arena["revision"], libraries={r["name"]: {k: r.get(k) for k in ("seconds", "cpu", "mb", "instructions", "timeout")} for r in rows if "/" not in r["name"]})

    def tool(self, project, to):
        """One of our programs, built in a clone of its own, so that nothing is written where the checker is."""
        dotnet, log = self.tree / ".dotnet/dotnet", self.log / f"build-{to}.txt"
        home = {"DOTNET_ROOT": str(dotnet.parent), "DOTNET_CLI_HOME": str(self.work / "home"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_NOLOGO": "1"}
        shutil.rmtree(self.work / to, ignore_errors=True)
        with log.open("w") as out:
            subprocess.run([dotnet, "build", project, "--disable-build-servers", "-c", "Release", "-o", self.work / to, "--nologo", "-v:q"],
                           cwd=self.clone(self.work / "tools"), env=clean(home), stdout=out, stderr=subprocess.STDOUT, check=True)
        return [dotnet, self.work / to / f"{project.split('/')[-1]}.dll"], clean(home)

    def large(self):
        program, env = self.tool("tools/Diesis.LargeFiles", "tool")
        folder = self.work / "large"
        folder.mkdir(exist_ok=True)
        tests = self.arena()["tests"]
        wrong = [test for test in tests if test["outcome"] == "reject"]
        small = next(test for test in tests if test["name"] == LARGE_OF)
        if digest(Path(small["path"])) != small["sha256"]:
            raise Failed(f"{small['path']} is not the test {LARGE_OF} of the Arena")
        # A line defines at most one term.
        longest = max((lines_of(Path(t["path"])), t["name"]) for t in wrong)
        if longest[0] > WORKERS_FROM:
            raise Failed(f"{longest[1]} has {longest[0]:,} lines, and the entry says that the wrong exports of the Arena are small")
        made, found = self.done.setdefault("made", {}), {}
        for copies, every, more_than in [*LARGE[self.name], *((name, host["every"], WORKERS_FROM) for name, host in self.done["largest"].items())]:
            host = folder / f"copies{copies}.ndjson" if isinstance(copies, int) else Path(copies)
            if isinstance(copies, int) and not (host.exists() and made.get(host.name) == digest(host)):
                host.unlink(missing_ok=True)
                subprocess.run([*program, "--copies", str(copies), "--of", small["path"], "--to", host], env=env, check=True)
                made[host.name] = digest(host)
                self.save()
            found[host.stem] = self.inside(host, made[host.name] if isinstance(copies, int) else self.done["largest"][copies]["contents"], wrong[::every], every, more_than, program, env)
        return dict(hosts=found, longest=longest)

    def inside(self, host, contents_of_host, wrong, every, more_than, program, env):
        """Runs the wrong tests inside of one large file, and counts the answers again: for each test and each place the wrong file rejected, and the right part accepted."""
        report, summary = self.work / f"large-{host.stem}.jsonl", self.work / f"large-{host.stem}.json"
        summary.unlink(missing_ok=True)
        # The same shell as for the tests.
        said = subprocess.run([*program, "--run", shlex.join(["/bin/sh", "-c", self.fields["run"]]), "--in", self.tree, "--large", host, "--part", f"1/{every}",
                               "--workers", str(self.options.large_side_by_side), *(word for folder in ("arena-bin", ".dotnet", "scripts") for word in ("--programs", folder)),
                               "--scratch", self.work / "large", "--report", report, "--summary", summary, self.list], env=env, stdout=subprocess.PIPE, text=True)
        print("  " + said.stdout.replace("\n", "\n  ").rstrip(), flush=True)
        (self.log / f"large-{host.stem}.txt").write_text(said.stdout)
        if said.returncode:
            raise Failed(f"{'SOMETHING WRONG IS ACCEPTED' if said.returncode == 1 else 'not every answer is as it has to be'} in {host.name}: {report}")
        asked = json.loads(summary.read_text())
        if [(test["Name"], test["Sha256"]) for test in asked["Tests"]] != [(test["name"], test["sha256"]) for test in wrong]:
            raise Failed(f"other tests were put into {host.name} than the wrong ones of the Arena")
        if asked["LargeSha256"] != contents_of_host or digest(host) != contents_of_host:
            raise Failed(f"{host} was changed while the tests ran")
        if asked["HostTerms"] <= more_than:
            raise Failed(f"{host.name} has {asked['HostTerms']:,} terms, and has to have more than {more_than:,}")
        answers, at = collections.defaultdict(set), collections.defaultdict(set)
        for row in map(json.loads, report.read_text().splitlines()):
            if row["Exit"] in (0, 1):  # the others ran again, and the program says how many
                answers[row["Key"], row["Place"], row["What"]].add(row["Exit"])
                at[row["Key"]].add(row["At"])
        put = [test for test in asked["Tests"] if test["WhyNot"] is None]
        for test in put:
            if any(answers[test["Key"], place, what] != {exit} for place in PLACES for what, exit in (("wrong", 1), ("right", 0))) or len(at[test["Key"]]) != len(PLACES):
                raise Failed(f"{test['Name']} does not have its six answers at three places of {host.name}")
        if not put:
            raise Failed(f"no test was put into {host.name}")
        return dict(tests=len(put), terms=asked["HostTerms"], runs=2 * len(PLACES) * len(put), again=asked["Again"], contents=contents_of_host,
                    left_out={test["Name"]: test["WhyNot"] for test in asked["Tests"] if test["WhyNot"] is not None})

    def model(self):
        program, env = self.tool("proving/Diesis.Proving", "proving")
        made = self.work / "model"
        shutil.rmtree(made, ignore_errors=True)
        made.mkdir()
        machine = self.tree / "arena-bin/largo/Diesis.Largo.Machine.dll"
        with (self.log / "model.txt").open("w") as log:
            subprocess.run([*program, "--model", machine, *CLASSES, "--out", made], env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        for name in MODELS:
            if (made / f"{name}.lean").read_bytes() != (self.tree / f"proving/largo/Proofs/{name}.lean").read_bytes():
                raise Failed(f"the model of {machine} has another {name}.lean than the one that the proof is about")
        return dict(machine=digest(machine), lines=lines_of(made / "Compiled.lean"))

    def proof(self):
        dotnet, here = self.tree / ".dotnet", self.clone(self.work / "tools")
        home = {"DOTNET_ROOT": str(dotnet), "DOTNET_CLI_HOME": str(self.work / "home"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_NOLOGO": "1", "PATH": f"{dotnet}:{os.environ['PATH']}",
                "LARGO_WORK": str(self.work / "proof")}
        shutil.rmtree(self.work / "proof", ignore_errors=True)
        command = ["bash", "proving/largo/check.sh", "check", *([self.options.con_leche.resolve()] if self.options.con_leche else [])]
        with (self.log / "proof.txt").open("w") as log:
            subprocess.run(command, cwd=here, env=clean(home), stdout=log, stderr=subprocess.STDOUT, check=True)
        if "Lean has checked the proofs about the machine of today" not in (self.log / "proof.txt").read_text():
            raise Failed(f"Lean did not say that the proof is checked: {self.log / 'proof.txt'}")
        self.is_commit(here)
        return dict(files=sha(contents(self.work / "proof/Proofs")), con_leche=str(self.options.con_leche or ""))

    def second(self):
        """Lean made the proof and checked it. Here programs that share no code with Lean's kernel read all of it again."""
        proofs, export = self.work / "proof/Proofs", self.work / "stored.ndjson"
        if sha(contents(proofs)) != self.done["steps"]["proof"]["files"]:
            raise Failed(f"{proofs} is not what the step proof left")
        # They come with Lean: the exporter, con-leche and nanoda.
        bin = Path(subprocess.check_output(["elan", "which", "lean"], cwd=proofs, env=clean(), text=True).strip()).parent
        programs = {name: digest(bin / name) for name in ("lean", "leanexport", "con-leche", "nanoda_bin")}
        with export.open("w") as out, (self.log / "export.txt").open("w") as log:
            subprocess.run(["lake", "env", bin / "leanexport", "Stored", "--", *THEOREMS], cwd=proofs, env=clean(), stdout=out, stderr=log, check=True)
        written = digest(export)
        with export.open("rb") as file:
            declarations = sum(line.startswith(DECLARATIONS) for line in file)
        # nanoda refuses every axiom that is not named here, and prints what the theorems say.
        config = self.work / "nanoda.json"
        config.write_text(json.dumps(dict(export_file_path=str(export), permitted_axioms=["propext", "Classical.choice", "Quot.sound"], unpermitted_axiom_hard_error=True,
                                          nat_extension=True, string_extension=True, num_threads=4, stack_size_bytes=1 << 30, pp_declars=THEOREMS, pp_to_stdout=True, print_success_message=True)))
        with self.fast() as fast:
            # Each says how many declarations it has read. nanoda counts the types, constructors and recursors of a block one by one.
            checkers = {"Diesis": (fast.fields["run"], fast.tree, r"^\s*([\d,]+) declarations, [\d,]+ terms"),
                        "con-leche": (f"exec '{bin}/con-leche' --jobs=4 \"$IN\"", self.work, r"accepted (\d+) declarations"),
                        "nanoda": (f"exec '{bin}/nanoda_bin' '{config}'", self.work, r"Checked (\d+) declarations with no errors")}
            rows = {}
            for name, (lines, folder, count) in checkers.items():
                log = self.log / f"second-{name}.txt"
                rows[name] = measured(lines, folder, export, log, None)
                read = re.search(count, log.read_text(), re.M)
                rows[name]["declarations"] = int(read[1].replace(",", "")) if read else 0
                print(f"  {name}: {rows[name]}", flush=True)
        if wrong := [name for name, row in rows.items() if row["exit"]]:
            raise Failed(f"{', '.join(wrong)} did not accept {export}")
        if other := [name for name, row in rows.items() if row["declarations"] < declarations or name != "nanoda" and row["declarations"] > declarations] or not declarations:
            raise Failed(f"{export} has {declarations} declarations, and {other} read another number of them")
        said = (self.log / "second-nanoda.txt").read_text()
        if missing := [name for name in THEOREMS if name not in said]:
            raise Failed(f"{export} does not have {', '.join(missing)}")
        if digest(export) != written or programs != {name: digest(bin / name) for name in programs}:
            raise Failed(f"{export} or one of the programs was changed while they ran")
        return dict(bytes=export.stat().st_size, declarations=declarations, export=written, programs=programs, checkers=rows)

    @contextlib.contextmanager
    def fast(self):
        """The entry diesis, built for the same commit and not changed since."""
        folder = (self.options.fast or self.work.parent / "diesis").resolve()
        if not (folder / "ready.json").exists():
            raise Failed(f"{folder} has no build of the entry diesis. Run that one first")
        fast = object.__new__(Run)
        fast.name, fast.work, fast.tree = "diesis", folder, folder / "src"
        fast.done = json.loads((folder / "ready.json").read_text())
        if fast.done["commit"] != self.commit or not fast.passed("build"):
            raise Failed(f"{folder} has no build of {self.commit}")
        fast.commit, fast.fields = self.commit, entry(git("show", f"{self.commit}:arena/diesis.yaml", at=self.tree))
        fast.same()
        yield fast
        fast.same()

    def conclude(self):
        """The file for the Arena, with the numbers of this run and no others."""
        steps = self.done["steps"]
        open_steps = [name for name in STEPS[self.name] if not self.passed(name)]
        if not open_steps:
            self.same()
            self.arena()
            open_steps = [name for name in STEPS[self.name] if steps[name]["of"] != (dict(commit=self.commit) if name == "build" else self.belongs(name))]
        if open_steps:
            print(f"{self.name} at {self.commit} is NOT ready: {', '.join(open_steps)}")
            return 1
        version = ET.fromstring(git("show", f"{self.commit}:src/Diesis.Cli/Diesis.Cli.csproj", at=self.tree)).find("PropertyGroup/Version").text
        hosts = list(steps["large"]["hosts"].values())
        values = {"REV": self.commit, "VERSION": version, "large-tests": f"{hosts[0]['tests']:,}", "large-terms": f"{hosts[0]['terms'] / 1e6:.1f} million"}
        if len(LARGE[self.name]) > 1:
            values |= {"larger-tests": f"{hosts[1]['tests']:,}", "larger-terms": f"{hosts[1]['terms'] / 1e6:.0f} million"}
        text = re.sub(r"@([A-Za-z-]+)@", lambda m: values[m[1]] if m[1] in values else m[0], self.text)
        if left := re.search(r"@[A-Za-z-]+@", text):
            raise Failed(f"nothing measures {left[0]}")
        tests = steps["tests"]
        numbers = [f"Commit {self.commit}. All of this was run with one build of this commit, by the lines of the entry. The hash of all that this build left, with .NET, is `{steps['build']['clone']}`.", "",
                   f"- {tests['tests']} tests of the Arena at revision {tests['revision'][:8]}: {tests['accepted']} accepted, {tests['rejected']} rejected, "
                   f"{len(tests['declined'])} declined{' (' + ', '.join(tests['declined']) + ')' if tests['declined'] else ''}, all as expected.", ""]
        numbers += [f"- {name} gave no answer at first and ran again: {', '.join(ends)}." for name, ends in tests["again"].items()] + [""] * bool(tests["again"])
        numbers += [f"- {name} took {seconds:,} s by the clock, and the Arena allows {limit:,} s. The processors worked on it for {cpu:,} s." for name, (seconds, cpu, limit) in tests["slow"].items()] + [""] * bool(tests["slow"])
        numbers += ["| Library | Instructions | By the clock | Processors | Memory |", "|---|---:|---:|---:|---:|"]
        for name, row in tests["libraries"].items():
            count = f"{row['instructions'] / 1e9:,.2f} billion" if row["instructions"] else "not counted"
            numbers.append(f"| {name} | {count} | {row['seconds']:,.1f} s | {row['cpu']:,.1f} s | {row['mb'] / 1024:.1f} GiB |")
        numbers.append("")
        for host, row in steps["large"]["hosts"].items():
            numbers.append(f"- {row['tests']} wrong tests inside of `{host}`, a right export with {row['terms']:,} terms, each at three places: all rejected, and a right part of each accepted at the same place ({row['runs']:,} runs)."
                           + (f" Runs that gave no answer at first and ran again: {row['again']:,}." if row["again"] else "")
                           + "".join(f" Not put in: {name}, because {why}." for name, why in row["left_out"].items()))
        if "proof" in steps and steps["proof"]["con_leche"]:
            numbers.append("- For the proof, con-leche was taken from a clone that had been built before. The checkers of the next line have read all of it that the proof needs.")
        if "second" in steps:
            numbers.append(f"- The proof, {steps['second']['declarations']:,} declarations, written out and checked again by " + ", ".join(f"{name} ({row['cpu']:,.0f} s)" for name, row in steps["second"]["checkers"].items()) + ".")
        for path, said in zip(reversed(self.ready), ("\n".join(numbers) + "\n", text)):
            write(path, said)
        print(f"{self.name} at {self.commit} is ready: {self.ready[0]}")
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
    run.add_argument("--fast", type=Path, help="the folder of the entry diesis at the same commit, whose build checks the proof again (WORK/diesis)")
    run.add_argument("--largest", type=Path, action="append", default=[], help="one more right export for the step large, such as Mathlib's")
    run.add_argument("--largest-every", type=int, default=1, help="only every so many of the wrong tests go into the files of --largest (all)")
    run.add_argument("--side-by-side", type=int, default=6, help="how many small tests at a time")
    run.add_argument("--large-side-by-side", type=int, default=2, help="how many large files at a time")
    options = parser.parse_args(args)
    try:
        if options.command == "texts":
            wrong = check_texts(options.root, STEPS, options.write)
            print("\n".join(wrong) if wrong else "Each sentence of the entries has something behind it.")
            return 1 if wrong else 0
        steps = options.steps or STEPS[options.entry]
        if unknown := [step for step in steps if step not in STEPS[options.entry]]:
            raise Failed(f"{options.entry} has no step {unknown[0]}")
        entry_run = Run(options.entry, options.commit, options)
        try:
            return entry_run.conclude() if all(map(entry_run.step, steps)) else 1
        finally:
            entry_run.close()
    except Failed as why:
        print(why, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
