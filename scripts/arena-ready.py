#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Checks everything before one of our entries goes to the Lean Kernel Arena, and writes the file that goes there.

  arena-ready.py texts [--write]
        The descriptions in arena/*.yaml, and arena/evidence.md, which says for each of their sentences where that is proved, tested or measured.
        Fails if a sentence has nothing behind it, or if what stands there is not in the repository. --write takes over sentences that were changed.
  arena-ready.py run ENTRY COMMIT --data DATA --work WORK [--con-leche FOLDER] [--largest FILE]... [--steps A,B]
        ENTRY is diesis or diesis-largo. Everything is done with a fresh clone of COMMIT in WORK, built and run with the lines of its own arena/ENTRY.yaml:
          texts    as above, for this commit
          build    the lines under build
          tests    the lines under run, for every test that the Arena has, small and large (DATA is that of arena-tests.py)
          large    the same lines, for the Arena's wrong tests inside of large right exports (tools/Diesis.LargeFiles). --largest names more such exports
          model    diesis-largo: the Lean model of the assembly that was just built is the one that the proof is about
          proof    diesis-largo: Lean checks that proof (proving/largo/check.sh)
          second   diesis-largo: the proof is written out, and checked again by programs other than Lean: con-leche and nanoda, which Lean brings along,
                   and Diesis, which is built for that from the same commit
        An entry comes from one call that ran from its clone to the last check. So WORK is a new folder, and one that is there already is refused. A call that was ended,
        or in which something failed, begins again from the start in another folder. Nothing in the clone may change after the build. That is looked at before each answer is
        written down, and at the end the Arena has to have the tests that it had at the beginning.
        Then WORK/ENTRY.yaml is the file for the Arena, and WORK/ENTRY.md has the numbers for the pull request. The exit status is 0 only if they were written.
        --steps does only some of the steps, to try something. It never writes an entry."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import functools
import hashlib
import io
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
# What the lines under run use, in the clone.
PROGRAMS = ("arena-bin", ".dotnet", "scripts")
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
        # A machine that does other work is slower by the clock, and a run that is ended here ends the whole call. So it may take ten times the limit, and the processors' time is looked at, too.
        timer = ThreadPoolExecutor(1)
        waiting = timer.submit(os.wait4, process.pid, 0)
        try:
            _, status, used = waiting.result(10 * limit if limit else None)
        except TimeoutError:
            os.killpg(process.pid, signal.SIGKILL)
            _, status, used = waiting.result()
        timer.shutdown()
    ended = time.monotonic()
    process.returncode = os.waitstatus_to_exitcode(status)
    instructions = None
    if COUNTS and (said := re.search(r"^(\d+),,instructions", counts.read_text() if counts.exists() else "", re.M)):
        instructions = int(said[1])
    counts.unlink(missing_ok=True)
    # As it was measured: what is rounded here could be within a limit that it was not within.
    return dict(exit=process.returncode, seconds=ended - began, cpu=used.ru_utime + used.ru_stime, mb=used.ru_maxrss // 1024, instructions=instructions)


def in_words(row):
    return f"exit {row['exit']}, {row['seconds']:.2f} s, {row['cpu']:.2f} s of the processors, {row['mb']} MB"


def can_count():
    try:
        return "instructions" in subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", "--", "true"], capture_output=True, text=True, timeout=10).stderr
    except (OSError, subprocess.TimeoutExpired):
        return False


COUNTS = can_count()


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def lines_of(test):
    """How many lines a test has. What is counted is what has the checksum."""
    data = Path(test["path"]).read_bytes()
    if hashlib.sha256(data).hexdigest() != test["sha256"]:
        raise Failed(f"{test['path']} is not the test {test['name']} of the Arena")
    return sum(1 for _ in io.BytesIO(data))


def files_in(folder):
    """Everything in a folder but what git keeps for itself: files, links and folders."""
    for top, folders, names in os.walk(folder):
        if top == str(folder) and ".git" in folders:
            folders.remove(".git")
        yield from (os.path.join(top, name) for name in names + folders)


def mark(path, look=os.lstat):
    """Tells a file from every other one, and from itself after a change. A copy can have the size and the time of what it replaces, but not its number and the time at which it was put there."""
    said = look(path)
    return str(path), said.st_ino, said.st_mode, said.st_size, said.st_mtime_ns, said.st_ctime_ns


def marks(folder):
    return sorted(map(mark, [str(folder), *files_in(folder)]))


def contents(folder):
    """A line for each file in a folder: its name, who may run it, where it leads if it is a link, and the hash of what is in it. Two folders with the same lines are the same."""
    def line(path):
        kind = os.lstat(path).st_mode
        leads = f" -> {os.readlink(path)}" if stat.S_ISLNK(kind) else ""
        return f"{os.path.relpath(path, folder)}{leads} {stat.S_IMODE(kind):o} {digest(Path(path)) if os.path.isfile(path) else 'no file'}"

    with ThreadPoolExecutor(8) as pool:
        return "\n".join(pool.map(line, sorted(files_in(folder)))).encode(errors="surrogateescape").decode(errors="backslashreplace")


def sha(said):
    return hashlib.sha256(said.encode()).hexdigest()


def write_whole(path, text):
    """Gives a file its name only when all of it is written. A part of an entry can look like a whole one."""
    unfinished = path.with_name(path.name + ".unfinished")
    unfinished.write_text(text, encoding="utf-8")
    unfinished.replace(path)


def nothing_above(folder):
    """The build would read settings in any folder above the clone, also in the one right above it."""
    for above in folder.parents:
        if above.is_dir() and (read := [path.name for path in above.iterdir() if path.name.lower() in ABOVE]):
            raise Failed(f"the build would read {read[0]} in {above}, and the Arena does not have it")


class Clone:
    """The commit in a folder of its own. Once it is built, nothing in it may change."""

    def __init__(self, source, commit, to):
        nothing_above(to)
        self.commit, self.tree = commit, to
        subprocess.run(["git", "clone", "-q", "--no-checkout", source, to], env=clean(), check=True)
        subprocess.run(["git", "-c", "advice.detachedHead=false", "checkout", "-q", commit], cwd=to, env=clean(), check=True)
        self.is_commit("--untracked-files=all", "--ignored")

    def is_commit(self, *others):
        """What git knows in this folder is what the commit says. It reads all of it, whatever sizes and times say."""
        git("read-tree", "HEAD", at=self.tree)
        head, changed = git("rev-parse", "HEAD", at=self.tree).strip(), git("status", "--porcelain", *(others or ["--untracked-files=no"]), at=self.tree).strip()
        if head != self.commit or changed:
            raise Failed(f"{self.tree} is not {self.commit} without changes: {changed or head}")

    def build(self, fields, log):
        """Builds it with the lines of an entry, and writes down everything that is there then: programs, libraries, .NET, scripts and sources."""
        self.fields = fields
        shell(fields["build"], self.tree, log)
        nothing_above(self.tree)
        self.is_commit()
        self.marks = marks(self.tree)
        self.left = contents(self.tree)
        self.same()

    def same(self):
        """Nothing in the clone is another than the build left it. This looks at each file and reads none, so it can be done after each run."""
        if other := set(self.marks) ^ set(marks(self.tree)):
            names = sorted({os.path.relpath(path, self.tree) for path, *_ in other})
            raise Failed(f"{self.tree} is not without changes what the build of {self.commit} left: {', '.join(names[:5])}")


class Run:
    """One entry at one commit, from its clone to the file for the Arena. All of it is in a new folder, and nothing is taken over from another time."""

    def __init__(self, name, commit, options):
        self.name, self.options, self.work, self.done, self.arena = name, options, options.work, {}, None
        self.commit = git("rev-parse", "--verify", "--end-of-options", commit + "^{commit}", at=options.source).strip()
        # Another version of this script could ask for less, or for something that the entry does not say.
        if git("show", f"{self.commit}:scripts/arena-ready.py", at=options.source) != Path(__file__).read_text(encoding="utf-8"):
            raise Failed(f"{__file__} is not the one of {self.commit}. An entry is checked by the script of its own commit")
        stems = [file.stem for file in options.largest] + [f"copies{copies}" for copies, *_ in LARGE[name]]
        if len(set(stems)) != len(stems):
            raise Failed(f"two of the large files have the same name: {', '.join(stems)}")
        if gone := [str(file) for file in options.largest if not file.is_file()]:
            raise Failed(f"the large file {gone[0]} is not there")
        self.largest = {file: digest(file) for file in options.largest}
        nothing_above(self.work)
        try:
            self.work.mkdir(parents=True)
        except FileExistsError:
            raise Failed(f"{self.work} is there already. Every call makes a new folder, and takes nothing over from another one") from None
        self.log = self.work / "log"
        self.log.mkdir()
        self.clone = Clone(options.source, self.commit, self.work / "src")
        self.text = git("show", f"{self.commit}:arena/{name}.yaml", at=self.clone.tree)

    @functools.cached_property
    def tools(self):
        """One more clone, for our own programs, so that nothing is written where the checker is."""
        return Clone(self.options.source, self.commit, self.work / "tools")

    def tests_now(self):
        """The tests that the Arena has now, with its revision."""
        found = runpy.run_path(str(self.clone.tree / "scripts/arena-tests.py"))["sync"](self.options.data)
        if found["missing"]:
            raise Failed(f"tests that are not here: {', '.join(found['missing'])}")
        names, outcomes = [test["name"] for test in found["tests"]], {test["outcome"] for test in found["tests"]}
        if len(set(names)) != len(names) or not {"accept", "reject"} <= outcomes:
            raise Failed("the list of the tests has a name twice, or only one kind of test")
        return found

    def step(self, name):
        began = time.monotonic()
        try:
            if needs := [other for other in {"texts": (), "build": (), "second": ("build", "proof")}.get(name, ("build",)) if other not in self.done]:
                raise Failed(f"this needs the step {' and '.join(needs)}")
            if name in ("tests", "large") and self.arena is None:
                self.arena = self.tests_now()
            found = getattr(self, name)() or {}
            if "build" in self.done:
                self.clone.same()
            why = None
        except Failed as failed:
            why = str(failed)
        except subprocess.CalledProcessError as failed:
            why = f"{' '.join(map(str, failed.cmd))}: exit status {failed.returncode}"
        if why is None:
            self.done[name] = found
        print(f"{self.name} {name}: {'passed' if why is None else 'FAILED: ' + why} ({(time.monotonic() - began) / 60:.1f} min)", flush=True)
        return why is None

    def texts(self):
        if wrong := check_texts(self.clone.tree, [self.name]):
            raise Failed("; ".join(wrong))

    def build(self):
        self.clone.build(entry(self.text), self.log / "build.txt")
        (self.work / "built.txt").write_text(self.clone.left + "\n", encoding="utf-8")

    def tests(self):
        statuses = runpy.run_path(str(self.clone.tree / "scripts/arena-tests.py"))["STATUSES"]
        may_decline = set(json.loads((self.clone.tree / "arena/declined.json").read_text())[self.name])
        out = self.log / "tests"
        out.mkdir()

        def one(test):
            file, limit = Path(test["path"]), test.get("timeout")
            first = mark(file, os.stat)
            if digest(file) != test["sha256"]:
                raise Failed(f"{file} is not the test {test['name']} of the Arena")
            row = dict(test, **measured(self.clone.fields["run"], self.clone.tree, file, out / (test["name"].replace("/", "_") + ".txt"), limit))
            self.clone.same()
            if mark(file, os.stat) != first:
                raise Failed(f"{file} was changed while the checker read it")
            row["late"] = bool(limit) and row["seconds"] > limit and row["cpu"] > limit
            row["good"] = row["exit"] in statuses[test["outcome"]] or (row["exit"] == 2 and test["name"] in may_decline)
            if row["late"] or not row["good"] or "/" not in test["name"]:
                print(f"  {test['name']}: {in_words(row)}", flush=True)
            return row

        # The small ones side by side, and each library alone, as the Arena does it.
        with ThreadPoolExecutor(self.options.side_by_side) as pool:
            rows = list(pool.map(one, [t for t in self.arena["tests"] if "/" in t["name"]]))
        rows += [one(t) for t in self.arena["tests"] if "/" not in t["name"]]
        (self.work / "tests.json").write_text(json.dumps(rows, indent=1))
        wrong = [f"{r['name']} (exit {r['exit']})" for r in rows if not r["good"]] + [f"{r['name']} (over its time)" for r in rows if r["late"]]
        if wrong:
            raise Failed(f"{len(wrong)} of {len(rows)} tests: {', '.join(wrong)}")
        # Where either answer is right, none is right as well.
        named = sorted(r["name"] for r in rows if r["exit"] == 2 and r["outcome"] != "either")
        if set(named) != may_decline:
            raise Failed(f"arena/declined.json names {sorted(may_decline)}, and declined were {named}")
        return dict(rows=rows)

    def tool(self, project):
        """One of our programs, built for this run."""
        dotnet, to = self.clone.tree / ".dotnet/dotnet", self.work / project.split("/")[-1]
        home = clean({"DOTNET_ROOT": str(dotnet.parent), "DOTNET_CLI_HOME": str(self.work / "home"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_NOLOGO": "1"})
        with (self.log / f"build-{to.name}.txt").open("w") as out:
            subprocess.run([dotnet, "build", project, "--disable-build-servers", "-c", "Release", "-o", to, "--nologo", "-v:q"],
                           cwd=self.tools.tree, env=home, stdout=out, stderr=subprocess.STDOUT, check=True)
        return [dotnet, to / f"{to.name}.dll"], home

    def large(self):
        program, env = self.tool("tools/Diesis.LargeFiles")
        folder = self.work / "large"
        folder.mkdir()
        wrong = [test for test in self.arena["tests"] if test["outcome"] == "reject"]
        # One copy for all of them, so that nobody can change it between two.
        test, small = next(test for test in self.arena["tests"] if test["name"] == LARGE_OF), folder / f"{LARGE_OF}.ndjson"
        shutil.copyfile(test["path"], small)
        if digest(small) != test["sha256"]:
            raise Failed(f"{test['path']} is not the test {LARGE_OF} of the Arena")
        # A line defines at most one term.
        longest = max((lines_of(test), test["name"]) for test in wrong)
        if longest[0] > WORKERS_FROM:
            raise Failed(f"{longest[1]} has {longest[0]:,} lines, and the entry says that the wrong exports of the Arena are small")
        hosts = [(folder / f"copies{copies}.ndjson", every, more_than) for copies, every, more_than in LARGE[self.name]]
        for (host, *_), (copies, *_) in zip(hosts, LARGE[self.name]):
            subprocess.run([*program, "--copies", str(copies), "--of", small, "--to", host], env=env, check=True)
            self.largest[host] = digest(host)
        hosts += [(host, self.options.largest_every, WORKERS_FROM) for host in self.options.largest]
        return dict(hosts=[self.inside(host, wrong[::every], more_than, program, env) for host, every, more_than in hosts])

    def inside(self, host, wrong, more_than, program, env):
        """Runs the wrong tests inside of one large file, and counts the answers again: for each test and each place the wrong file rejected, and the right part accepted."""
        # Two folders, so that no name of a large file can make the one the other.
        report, asked = self.work / "large-answers" / f"{host.stem}.json", self.work / "large-tests" / f"{host.stem}.json"
        for file in (report, asked):
            file.parent.mkdir(exist_ok=True)
        asked.write_text(json.dumps(dict(tests=wrong)))
        # The same shell as for the tests.
        said = subprocess.run([*program, "--run", shlex.join(["/bin/sh", "-c", self.clone.fields["run"]]), "--in", self.clone.tree, *(word for name in PROGRAMS for word in ("--programs", name)),
                               "--large", host, "--workers", str(self.options.large_side_by_side), "--scratch", self.work / "large", "--report", report, asked], env=env, stdout=subprocess.PIPE, text=True)
        print("  " + said.stdout.replace("\n", "\n  ").rstrip(), flush=True)
        if said.returncode:
            raise Failed(f"{'SOMETHING WRONG IS ACCEPTED' if said.returncode == 1 else 'not every answer is as it has to be'} in {host.name}: {report}")
        found = json.loads(report.read_text())
        # A file that was named by --largest is the one that was there when the run began, and it still is.
        if found["LargeSha256"] != self.largest[host] or digest(host) != self.largest[host]:
            raise Failed(f"{host} is another file than before")
        if [(test["Name"], test["Sha256"]) for test in found["Tests"]] != [(test["name"], test["sha256"]) for test in wrong]:
            raise Failed(f"other tests were put into {host.name} than the wrong ones of the Arena")
        if found["HostTerms"] <= more_than:
            raise Failed(f"{host.name} has {found['HostTerms']:,} terms, and has to have more than {more_than:,}")
        put = [test for test in found["Tests"] if test["WhyNot"] is None]
        for test in put:
            answers = sorted((row["Place"], row["What"], row["Exit"]) for row in test["Rows"])
            if answers != sorted((place, what, exit) for place in PLACES for what, exit in (("wrong", 1), ("right", 0))) or len({row["At"] for row in test["Rows"]}) != len(PLACES):
                raise Failed(f"{test['Name']} does not have its six answers at three places of {host.name}")
        if not put:
            raise Failed(f"no test was put into {host.name}")
        return dict(name=host.stem, tests=len(put), terms=found["HostTerms"], left_out={test["Name"]: test["WhyNot"] for test in found["Tests"] if test["WhyNot"] is not None})

    def model(self):
        program, env = self.tool("proving/Diesis.Proving")
        made, machine = self.work / "model", self.clone.tree / "arena-bin/largo/Diesis.Largo.Machine.dll"
        made.mkdir()
        with (self.log / "model.txt").open("w") as log:
            subprocess.run([*program, "--model", machine, *CLASSES, "--out", made], env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        for name in MODELS:
            if (made / f"{name}.lean").read_bytes() != (self.clone.tree / f"proving/largo/Proofs/{name}.lean").read_bytes():
                raise Failed(f"the model of {machine} has another {name}.lean than the one that the proof is about")

    def proof(self):
        dotnet = self.clone.tree / ".dotnet"
        home = {"DOTNET_ROOT": str(dotnet), "DOTNET_CLI_HOME": str(self.work / "home"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_NOLOGO": "1", "PATH": f"{dotnet}:{os.environ['PATH']}",
                "LARGO_WORK": str(self.work / "proof")}
        command = ["bash", "proving/largo/check.sh", "check", *([self.options.con_leche] if self.options.con_leche else [])]
        with (self.log / "proof.txt").open("w") as log:
            subprocess.run(command, cwd=self.tools.tree, env=clean(home), stdout=log, stderr=subprocess.STDOUT, check=True)
        if "Lean has checked the proofs about the machine of today" not in (self.log / "proof.txt").read_text():
            raise Failed(f"Lean did not say that the proof is checked: {self.log / 'proof.txt'}")
        self.tools.is_commit()
        self.proved = contents(self.work / "proof/Proofs")

    def diesis(self):
        """The entry diesis, built for the same commit."""
        other = Clone(self.options.source, self.commit, self.work / "diesis")
        other.build(entry(git("show", f"{self.commit}:arena/diesis.yaml", at=other.tree)), self.log / "build-diesis.txt")
        return other

    def second(self):
        """Lean made the proof and checked it. Here programs that share no code with Lean's kernel read all of it again."""
        diesis, proofs, export = self.diesis(), self.work / "proof/Proofs", self.work / "stored.ndjson"
        if contents(proofs) != self.proved:
            raise Failed(f"{proofs} is not what the step proof left")
        # They come with Lean: the exporter, con-leche and nanoda.
        bin = Path(subprocess.check_output(["elan", "which", "lean"], cwd=proofs, env=clean(), text=True).strip()).parent
        with export.open("w") as out, (self.log / "export.txt").open("w") as log:
            subprocess.run(["lake", "env", bin / "leanexport", "Stored", "--", *THEOREMS], cwd=proofs, env=clean(), stdout=out, stderr=log, check=True)
        with export.open("rb") as file:
            declarations = sum(line.startswith(DECLARATIONS) for line in file)
        # nanoda refuses every axiom that is not named here, and prints what the theorems say.
        config = self.work / "nanoda.json"
        config.write_text(json.dumps(dict(export_file_path=str(export), permitted_axioms=["propext", "Classical.choice", "Quot.sound"], unpermitted_axiom_hard_error=True,
                                          nat_extension=True, string_extension=True, num_threads=4, stack_size_bytes=1 << 30, pp_declars=THEOREMS, pp_to_stdout=True, print_success_message=True)))
        # Each says how many declarations it has read. nanoda counts the types, constructors and recursors of a block one by one.
        checkers = {"Diesis": (diesis.fields["run"], diesis.tree, r"^\s*([\d,]+) declarations, [\d,]+ terms"),
                    "con-leche": (f"exec '{bin}/con-leche' --jobs=4 \"$IN\"", self.work, r"accepted (\d+) declarations"),
                    "nanoda": (f"exec '{bin}/nanoda_bin' '{config}'", self.work, r"Checked (\d+) declarations with no errors")}
        rows, what = {}, [mark(path, os.stat) for path in (export, config, bin / "con-leche", bin / "nanoda_bin")]
        for name, (lines, folder, count) in checkers.items():
            log = self.log / f"second-{name}.txt"
            rows[name] = measured(lines, folder, export, log, None)
            diesis.same()
            if what != [mark(path, os.stat) for path, *_ in what]:
                raise Failed(f"{export} or one of the programs was changed while they ran")
            read = re.search(count, log.read_text(), re.M)
            rows[name]["declarations"] = int(read[1].replace(",", "")) if read else 0
            print(f"  {name}: {in_words(rows[name])}, {rows[name]['declarations']:,} declarations", flush=True)
        if wrong := [name for name, row in rows.items() if row["exit"]]:
            raise Failed(f"{', '.join(wrong)} did not accept {export}")
        if other := [name for name, row in rows.items() if row["declarations"] < declarations or name != "nanoda" and row["declarations"] > declarations] or not declarations:
            raise Failed(f"{export} has {declarations} declarations, and {other} read another number of them")
        said = (self.log / "second-nanoda.txt").read_text()
        if missing := [name for name in THEOREMS if name not in said]:
            raise Failed(f"{export} does not have {', '.join(missing)}")
        return dict(declarations=declarations, checkers=rows)

    def conclude(self):
        """The file for the Arena, with the numbers of this run."""
        of = lambda tests: {test["name"]: [test["outcome"], test["sha256"], test.get("timeout")] for test in tests}
        before, now = of(self.arena["tests"]), of(self.tests_now()["tests"])
        if other := sorted(name for name in before | now if before.get(name) != now.get(name)):
            raise Failed(f"the Arena has other tests than at the beginning: {', '.join(other)}")
        self.clone.same()
        if contents(self.clone.tree) != self.clone.left:
            raise Failed(f"{self.clone.tree} is not what the build left, though it looks the same")
        version = ET.fromstring(git("show", f"{self.commit}:src/Diesis.Cli/Diesis.Cli.csproj", at=self.clone.tree)).find("PropertyGroup/Version").text
        hosts, rows = self.done["large"]["hosts"], self.done["tests"]["rows"]
        values = {"REV": self.commit, "VERSION": version, "large-tests": f"{hosts[0]['tests']:,}", "large-terms": f"{hosts[0]['terms'] / 1e6:.1f} million"}
        if len(LARGE[self.name]) > 1:
            values |= {"larger-tests": f"{hosts[1]['tests']:,}", "larger-terms": f"{hosts[1]['terms'] / 1e6:.0f} million"}
        text = re.sub(r"@([A-Za-z-]+)@", lambda m: values[m[1]] if m[1] in values else m[0], self.text)
        if left := re.search(r"@[A-Za-z-]+@", text):
            raise Failed(f"nothing measures {left[0]}")
        declined = sorted(r["name"] for r in rows if r["exit"] == 2)
        numbers = [f"Commit {self.commit}. All of this was run in one go with one build of this commit, by the lines of the entry. The hash of all that this build left, with .NET, is `{sha(self.clone.left)}`.", "",
                   f"- {len(rows)} tests of the Arena at revision {self.arena['revision'][:8]}: {sum(r['exit'] == 0 for r in rows)} accepted, {sum(r['exit'] == 1 for r in rows)} rejected, "
                   f"{len(declined)} declined{' (' + ', '.join(declined) + ')' if declined else ''}, all as expected."]
        numbers += [f"- {r['name']} took {r['seconds']:,.1f} s by the clock, and the Arena allows {r['timeout']:,} s. The processors worked on it for {r['cpu']:,.1f} s."
                    for r in rows if r.get("timeout") and r["seconds"] > r["timeout"]]
        numbers += ["", "| Library | Instructions | By the clock | Processors | Memory |", "|---|---:|---:|---:|---:|"]
        for row in (row for row in rows if "/" not in row["name"]):
            count = f"{row['instructions'] / 1e9:,.2f} billion" if row["instructions"] else "not counted"
            numbers.append(f"| {row['name']} | {count} | {row['seconds']:,.1f} s | {row['cpu']:,.1f} s | {row['mb'] / 1024:.1f} GiB |")
        numbers.append("")
        for host in hosts:
            numbers.append(f"- {host['tests']} wrong tests inside of `{host['name']}`, a right export with {host['terms']:,} terms, each at three places: all rejected, and a right part of each accepted at the same "
                           f"place ({2 * len(PLACES) * host['tests']:,} runs)." + "".join(f" Not put in: {name}, because {why}." for name, why in host["left_out"].items()))
        if "proof" in self.done and self.options.con_leche:
            numbers.append("- For the proof, con-leche was taken from a clone that had been built before. The checkers of the next line have read all of it that the proof needs.")
        if "second" in self.done:
            numbers.append(f"- The proof, {self.done['second']['declarations']:,} declarations, written out and checked again by "
                           + ", ".join(f"{name} ({row['cpu']:,.0f} s)" for name, row in self.done["second"]["checkers"].items()) + ".")
        write_whole(self.work / f"{self.name}.md", "\n".join(numbers) + "\n")
        write_whole(self.work / f"{self.name}.yaml", text)
        print(f"{self.name} at {self.commit} is ready: {self.work / self.name}.yaml")


def number(text):
    """A number from 1 on, as an option."""
    if (said := int(text)) < 1:
        raise ValueError
    return said


def path(text):
    """A path as an option. Everybody gets the whole one, because not every program runs in the same folder."""
    return Path(text).resolve()


def main(args):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    texts = commands.add_parser("texts")
    texts.add_argument("--write", action="store_true")
    texts.add_argument("--root", type=Path, default=ROOT)
    run = commands.add_parser("run")
    run.add_argument("entry", choices=STEPS)
    run.add_argument("commit")
    run.add_argument("--data", type=path, required=True)
    run.add_argument("--work", type=path, required=True, help="a folder that is not there yet")
    run.add_argument("--source", type=path, default=ROOT, help="the repository to clone (this one)")
    run.add_argument("--con-leche", type=path, help="a clone of con-leche at the revision of the proof, which Lean then need not fetch")
    run.add_argument("--largest", type=path, action="append", default=[], help="one more right export for the step large, such as Mathlib's. That it is right is what you say")
    run.add_argument("--largest-every", type=number, default=1, help="only every so many of the wrong tests go into the files of --largest (all)")
    run.add_argument("--side-by-side", type=number, default=6, help="how many small tests at a time")
    run.add_argument("--large-side-by-side", type=number, default=2, help="how many large files at a time")
    run.add_argument("--steps", type=lambda text: text.split(","), help="only these, to try something. This writes no entry")
    options = parser.parse_args(args)
    try:
        if options.command == "texts":
            wrong = check_texts(options.root, STEPS, options.write)
            print("\n".join(wrong) if wrong else "Each sentence of the entries has something behind it.")
            return 1 if wrong else 0
        steps = STEPS[options.entry]
        if unknown := [step for step in options.steps or () if step not in steps]:
            raise Failed(f"{options.entry} has no step {unknown[0]}")
        entry_run = Run(options.entry, options.commit, options)
        passed = all(entry_run.step(step) for step in steps if options.steps is None or step in options.steps)
        if options.steps is not None:
            print("Only some steps, so this writes no entry.")
            return 1
        if passed:
            entry_run.conclude()
        return 0 if passed else 1
    except Failed as why:
        print(why, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
