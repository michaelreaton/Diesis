#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Counts how many methods of public .NET libraries, and of Diesis's own kernel, have a model, and writes that into the progress report, the README and the pictures.

  python3 proving/scripts/count-models.py             Counts for the version in the project files, as it is committed. It needs the .NET SDK, about 400 MB of downloads, and some minutes on many cores.
  python3 proving/scripts/count-models.py --again     The same for a version that has its numbers already. They are replaced.
  python3 proving/scripts/count-models.py --due       Says what is another now than it was for the last count, such as the kernel, and counts nothing.
  python3 proving/scripts/count-models.py --offline   Writes the pages again from proving/docs/progress.json, after a change of the words below.
  python3 proving/scripts/count-models.py --pin       For whoever changes proving/libraries.json: asks NuGet what each library needs, and writes that and the SHA-256 of each download into the list.

The workflow publish-count.yml does it in parts, on several machines:

  ... --part 1/4 --tally FILE                         Counts a part, and writes only the sums.
  ... --tallies FILE... --data NEW                    Puts the sums of all parts together as the next progress.json, and writes no page.
  ... --take NEW                                      Takes such a file when it has the right form and changes nothing but the count, and writes the pages from it.

proving/libraries.json names the libraries, with the file that is counted, what it needs beside it, and the SHA-256 of everything that is downloaded. All of it comes from nuget.org and from one
public release on GitHub. It is unpacked and read, and nothing in it is ever run: the program that counts opens each library as a file, and ends with an error if one was loaded.

The figures are in proving/docs/progress.json, and the words around them are here. With them stands what was counted: the version of Lean, and the state in git of all that the program, the kernel and
the list are made of. Parts of a count that do not agree in that are no count, and check-reports.py --release lets no version out whose sources are others than the counted ones.

What a person wrote about a version stands in the pages outside of the marks, and stays. But each number in it has to be one that the figures have, or stand in words that "by hand" in progress.json has
together with the count that they are true for. Otherwise nothing is written, and the exit status is 1. That does not see everything: a number that the figures have for something else passes, and so
does one that is spelled out.
A method for which the translator ends with an error is a fault of ours, and so is a library that cannot be read, or code in it, if the list does not name that method. It is named, the others are counted
all the same, and then nothing is written either."""
import argparse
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
import urllib.request
import zipfile
import zlib
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LIST, DATA, PAGE, README, DRAW = "proving/libraries.json", "proving/docs/progress.json", "proving/docs/progress.md", "README.md", "docs/images/draw.py"
PROJECT, PROGRAM = "proving/Diesis.Proving/Diesis.Proving.csproj", "proving/Diesis.Proving.Agreement"
# All that decides the numbers: what the kernel and the program that counts are built from, the list, and this script, which puts the libraries into their folders and the reasons into groups.
SHARED = [f"proving/Diesis.Proving.Tests/{name}.cs" for name in ("CompiledCodeSupport", "SameObjects", "SteadyObject")]
INPUTS = ("src", "proving/Diesis.Proving", PROGRAM, *SHARED, LIST, "proving/scripts/count-models.py", "Directory.Build.props", "global.json")
KERNEL = "Diesis.Core"
NUGET = "https://api.nuget.org/v3-flatcontainer/{0}/{1}/{0}.{1}.nupkg"
OUTCOMES = {"Model": "model", "Condition": "condition", "Generic": "generic", "Refused": "refused"}
KINDS, WITH_MODEL = tuple(OUTCOMES.values()), ("model", "condition")
BYTES_IN_A_PART = 400_000  # of a library, so that the largest ones do not hold up the others
VERSION, DAY = r"\d+\.\d+\.\d+", r"\d{4}-\d\d-\d\d"
WORDS = "no one two three four five six seven eight nine ten eleven twelve".split()
BEGIN, END = "<!-- {}: written by proving/scripts/count-models.py -->\n", "<!-- end of {} -->\n"
# What stops a method, in groups that a reader understands. The first one that fits counts.
REASONS = (
    ("no code", "No code to read, because it is not C# or in an assembly that was missing", r"without code of its own|missing assembly|may not load|that is not found"),
    ("static", "Static fields, and constructors whose class Diesis cannot read", r"static|stsfld|volatile"),
    ("calls", "Which method runs is not known before the program runs: interfaces, virtual methods, delegates",
     r"^an interface|may be of another method|delegate|of a method that asks|dictionary with keys|a comparison of objects|a call of "),
    ("types", "What only the running program knows about a type", r"type object|instr isinst|castclass|unbox|a test of an object|object of an unknown type|type handle|a box"),
    ("memory", "Direct work with memory: pointers, layouts, instructions of the processor",
     r"pointer|layout of its own|runtime replaces|sizeof|nint|nuint|conv\.[ui]$|conv\.ovf\.[ui]|processor|memory that is not cleared|span in a field|ind\.|GetRawStringData|reference to a|localloc|fixed|stackalloc"),
    ("null", "A reference that may be null where nothing says so", r"null|may be missing|is there"),
    ("shared", "An array or object that is changed and that more than one place can reach",
     r"array|object|struct|others|one place|list|reference|may have already|variable of a class|given back|read before"),
    ("other", "Other reasons", r""),
)
# What the translator says of code that it could not read. That may be a damaged file, and then it says nothing about the method.
UNREADABLE = r"code that cannot be read|a damaged |the unreadable assembly "
# The properties that decide what the compiler makes, whatever the machine has set. MSBuild takes each variable of the environment for a property.
PROPERTIES = {"Configuration": "Release", "NetVersion": "11.0", "DiesisPlaces": "false", "DiesisBareArrays": "false", "PublishAot": "false", "Optimize": "true", "CheckForOverflowUnderflow": "false"}


# The form of the data, down to the last key: a text has a pattern, a list has one form for all that is in it, and a pair stands for any number of keys with a pattern. The pages take all of it word for word.
COUNTS = {kind: int for kind in KINDS}
FROM = {"lean": r"\d+\.\d+\.\d+(-rc\d+)?", **{name: r"[0-9a-f]{40}" for name in INPUTS}}
LIBRARY = r"[A-Za-z0-9][\w.-]{0,80}"
FORM = {
    "version": VERSION, "counted": DAY, "counted from": FROM, "libraries": (LIBRARY, {"version": r"(\.NET )?\d+(\.\d+){1,3}", **COUNTS}), "reasons": {key: int for key, *_ in REASONS}, "kernel": COUNTS,
    "history": [{"version": VERSION, "date": DAY, "models": int}],
    "by hand": {
        "proofs about the kernel": {"proofs": int, "methods": int, "date": DAY},
        "runs beside .NET": {"version": VERSION, "libraries": int, "runs": [{"dotnet": r"\d+", "methods": int, "inputs": int, "different": int}]},
        "sentences": [{"version": VERSION, "models": int, "words": r"[^\x00-\x1f]+"}],
    },
}
TALLY = {"counted from": FROM, "pieces": [{"library": LIBRARY, "part": int, "of": int, "methods": int, **COUNTS, "refused": ("|".join(key for key, *_ in REASONS), int)}]}


class Unfit(Exception):
    """Something is not as the count or the words expect it, so a person has to look."""


def held(pattern, value):
    if type(value) is not str or not re.fullmatch(pattern, value, re.ASCII):
        raise Unfit(f"{str(value)[:80]!r} has another form than {pattern}")
    return value


def fits(form, value, at):
    """Whether something from a file has the form that it should."""
    if form is int:
        if type(value) is not int or not 0 <= value < 10**9:
            raise Unfit(f"{at} is {str(value)[:80]!r}, and no count")
    elif type(form) is str:
        held(form, value)
    elif type(value) is not (list if type(form) is list else dict) or type(form) is dict and set(value) != set(form):
        raise Unfit(f"{at} has other parts than it should")
    else:
        for key, part in enumerate(value) if type(form) is list else value.items():
            if type(form) is tuple:
                held(form[0], key)
            fits(form[0] if type(form) is list else form[1] if type(form) is tuple else form[key], part, f"{at}, {key}")
    return value


def load(text):
    """JSON in which no key is there twice. Python takes the last one, and nobody would hear of the other."""
    def unique(pairs):
        if twice := sorted({key for key, n in Counter(key for key, _ in pairs).items() if n > 1}):
            raise Unfit(f"{', '.join(twice)} is there twice in one place")
        return dict(pairs)

    return json.loads(text, object_pairs_hook=unique)


def spelled(n):
    return WORDS[n] if n < len(WORDS) else f"{n:,}"


def day(text):
    try:
        d = date.fromisoformat(held(DAY, text))
    except ValueError as fault:
        raise Unfit(f"{text} is no day") from fault
    return f"{d.day} {d:%B} {d.year}"


def share(part, whole, digits=0):
    return f"{100 * part / max(1, whole):.{digits}f} %"


# What is counted

def version_of(root):
    found = re.findall(r"<Version>(.*?)</Version>", (root / PROJECT).read_text(encoding="utf-8"))
    return held(VERSION, " and ".join(found))


def newest_lean(root):
    return json.loads(subprocess.run(["bash", str(root / "scripts/check-lean-profiles.sh"), "list"], check=True, capture_output=True, text=True).stdout)[-1]


def counted_from(root):
    """The version of Lean, and the state in git of everything that decides the numbers. Two counts with the same one have the same numbers."""
    git = lambda *command: subprocess.run(["git", "-C", str(root), *command], check=True, capture_output=True, text=True).stdout.splitlines()
    if changed := git("status", "--porcelain", "--untracked-files=all", "--", *INPUTS):
        raise Unfit(f"nobody could say later what was counted. Commit this first: {', '.join(line[3:] for line in changed)}")
    # The compiler takes these also when git leaves them out of its answer above. What an earlier build has left in the folders of a project is not taken.
    hidden = [name for name in git("ls-files", "--others", "--ignored", "--exclude-standard", "--", *INPUTS) if re.search(r'(?i)\.(cs|resx|user|props|targets|rsp)"?$', name)]
    if taken := [name for name in hidden if not re.match(r'"?(src|proving)/[^/]+/(bin|obj)/', name)]:
        raise Unfit(f"git ignores a file that the compiler takes. Remove it, or put it into the repository: {', '.join(taken)}")
    found = {name: state.split()[2] for state, name in (line.split("\t") for line in git("ls-tree", "HEAD", "--", *INPUTS))}
    # MSBuild and NuGet read such a file without being told.
    more = [name for name in git("ls-tree", "--name-only", "HEAD", "./", "proving/") if re.search(r"(?i)(^|/)(directory\..*\.(props|targets|rsp)|nuget\.config|global\.json)$", name) and name not in INPUTS]
    if more or set(found) != set(INPUTS):
        raise Unfit(f"INPUTS in count-models.py does not fit the repository any more: {', '.join([*more, *sorted(set(INPUTS) - set(found))])}")
    return fits(FROM, {"lean": newest_lean(root), **{name: found[name] for name in INPUTS}}, "what is counted")


def due(root, data):
    """What is another now than it was for the count, in words. Nothing when the numbers are those of what is here."""
    now, then = counted_from(root), data["counted from"]
    found = [f"this is version {version_of(root)}, and the count is of {data['version']}"] if version_of(root) != data["version"] else []
    return found + [f"{'the version of Lean' if name == 'lean' else name} is another than the one that was counted" for name in now if now[name] != then[name]]


# The files that are counted

def download(key, sha256, cache):
    """The bytes of a package on nuget.org, "Id Version", or of an address. What has another SHA-256 than the list is not looked at."""
    url = key if key.startswith("https://") else NUGET.format(*key.lower().split())
    kept = cache / url.rsplit("/", 1)[1]
    if not kept.exists() or hashlib.sha256(kept.read_bytes()).hexdigest() != sha256:
        cache.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url, timeout=300) as answer:
            data = answer.read()
        if (found := hashlib.sha256(data).hexdigest()) != sha256:
            raise Unfit(f"{url} has the SHA-256 {found}, and {LIST} says {sha256}")
        part = kept.with_suffix(f".{os.getpid()}")
        part.write_bytes(data)
        part.replace(kept)
    return kept.read_bytes()


def in_program(data):
    """The libraries in a .NET program that is a single file, by their names. Its list of files is described in the source of .NET, in docs/design/features/bundle of dotnet/runtime."""
    sign = bytes.fromhex("8b1202b96a612038727b930214d7a03213f5b9e6efae3318ee3b2dce24b36aae")
    at, found = struct.unpack_from("<q", data, data.index(sign) - 8)[0], {}

    def take(form):
        nonlocal at
        value, = struct.unpack_from("<" + form, data, at)
        at += struct.calcsize("<" + form)
        return value

    def text():
        nonlocal at
        size = shift = 0
        while True:
            more = take("B")
            size, shift = size | (more & 127) << shift, shift + 7
            if more < 128:
                at += size
                return data[at - size:at].decode()

    version, _, count, _ = take("I"), take("I"), take("i"), text()
    if version != 6:
        raise Unfit(f"a program that is a single file has the form {version}, and only form 6 can be read")
    for _ in range(5):
        take("q")
    for _ in range(count):
        offset, size, packed, _, name = take("q"), take("q"), take("q"), take("B"), text()
        if name.endswith(".dll") and "/" not in name:
            found[name] = zlib.decompress(data[offset:offset + packed], -15) if packed else data[offset:offset + size]
            if len(found[name]) != size:
                raise Unfit(f"{name} in a program has {len(found[name])} bytes, and not {size}")
    return found


def unpack(files, folder):
    """Writes files by their names alone, so that none lands anywhere else."""
    folder.mkdir(parents=True, exist_ok=True)
    for name, data in files:
        (folder / held(r"[\w.-]+\.dll", name.rsplit("/", 1)[-1])).write_bytes(data)


def sources(listed, libraries):
    """Everything that is downloaded for these libraries."""
    return {*listed["dotnet"].values(), *(library["from"] for library in libraries), *(need.rsplit(" ", 1)[0] for library in libraries for need in library.get("needs", []))}


def lay_out(listed, folder, cache, names):
    """Puts each library into a folder with what it needs, and gives back where it is and where its .NET is."""
    wanted = [library for library in listed["libraries"] if library["name"] in names]
    keys = sources(listed, wanted)
    with ThreadPoolExecutor(8) as pool:
        got = dict(zip(keys, pool.map(lambda key: download(key, listed["sha256"][key], cache), keys)))
    archives = {key: zipfile.ZipFile(io.BytesIO(data)) for key, data in got.items()}
    dotnet = {version: folder / f"dotnet-{version}" for version in listed["dotnet"]}
    runtime_of = {key: dotnet[version] for version, key in listed["dotnet"].items()}
    for version, key in listed["dotnet"].items():
        own = [name for name in archives[key].namelist() if name.startswith("runtimes/") and name.endswith(".dll")]
        unpack(((name, archives[key].read(name)) for name in own), dotnet[version])
    places = {KERNEL: (folder / KERNEL / f"{KERNEL}.dll", dotnet["11.0"])}
    for library in wanted:
        source, file = library["from"], library["file"]
        if source in runtime_of:  # a part of .NET, with all of it beside it
            places[library["name"]] = (runtime_of[source] / file.rsplit("/", 1)[1], runtime_of[source])
        elif "!" in file:  # in a program that brings its own .NET
            program, file = file.split("!")
            own = folder / re.sub(r"\W+", "-", source.rsplit("/", 1)[1])
            if not own.exists():
                unpack(in_program(archives[source].read(program)).items(), own)
            places[library["name"]] = (own / file, own)
        else:
            own = folder / library["name"]
            needs = [need.rsplit(" ", 1) for need in library.get("needs", [])]
            unpack([(name, archives[key].read(name)) for key, name in needs] + [(file, archives[source].read(file))], own)
            places[library["name"]] = (own / file.rsplit("/", 1)[1], dotnet["10.0"])
    return places


def pin(listed, cache):
    """What each package needs, as NuGet itself decides it for a program for .NET 10, and the SHA-256 of all downloads. NuGet only reads packages here, and builds nothing."""
    ours = {*listed["dotnet"].values()}

    def needs(library):
        if library["from"] in ours or "!" in library["file"]:
            return {key: value for key, value in library.items() if key != "needs"}
        name, version = library["from"].split()
        with tempfile.TemporaryDirectory() as folder:
            for file in ("Directory.Build.props", "Directory.Build.targets", "Directory.Packages.props"):
                (Path(folder) / file).write_text("<Project />", encoding="utf-8")
            (Path(folder) / "needs.csproj").write_text(
                '<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net10.0</TargetFramework><NuGetAudit>false</NuGetAudit></PropertyGroup>'
                f'<ItemGroup><PackageReference Include="{name}" Version="[{version}]" /></ItemGroup></Project>', encoding="utf-8")
            subprocess.run(["dotnet", "restore", folder, "--source", "https://api.nuget.org/v3/index.json", "--nologo", "-v:q"], check=True)
            assets = json.loads((Path(folder) / "obj/project.assets.json").read_text(encoding="utf-8"))
        found = [f"{key.replace('/', ' ')} {file}" for key, package in next(iter(assets["targets"].values())).items() if key.lower() != f"{name}/{version}".lower()
                 for file in package.get("runtime", {}) if file.endswith(".dll")]
        # NuGet may choose another file of the package itself. The one that the list names is counted.
        return {**library, "needs": sorted(found)}

    with ThreadPoolExecutor(4) as pool:
        libraries = list(pool.map(needs, listed["libraries"]))
    keys = sorted(sources(listed, libraries), key=str.lower)

    def digest(key):
        url = key if key.startswith("https://") else NUGET.format(*key.lower().split())
        # A package of one version never changes. So a download that has another SHA-256 than before is a fault, and not a new one.
        if key in listed.get("sha256", {}):
            download(key, listed["sha256"][key], cache)
            return listed["sha256"][key]
        with urllib.request.urlopen(url, timeout=300) as answer:
            return hashlib.sha256(answer.read()).hexdigest()

    with ThreadPoolExecutor(8) as pool:
        digests = dict(zip(keys, pool.map(digest, keys)))
    lines = ",\n".join("  " + json.dumps(library) for library in libraries)
    sums = ",\n".join(f"  {json.dumps(key)}: {json.dumps(value)}" for key, value in digests.items())
    return f'{{\n "about": {json.dumps(listed["about"])},\n "dotnet": {json.dumps(listed["dotnet"])},\n "libraries": [\n{lines}\n ],\n "sha256": {{\n{sums}\n }}\n}}\n'


# The count

def build(lean):
    """The program that counts, and with it the kernel that is counted."""
    given = [f"-p:{name}={value}" for name, value in {"LeanVersion": lean, **PROPERTIES}.items()]
    # The projects add to this one, so it cannot be given.
    clean = {name: value for name, value in os.environ.items() if name.lower() != "defineconstants"}
    # CI builds it with the analyzers. They change nothing in it, and take longer than the rest.
    subprocess.run(["dotnet", "build", str(ROOT / PROGRAM), *given, "-p:RunAnalyzers=false", "--nologo", "-v:q"], check=True, env=clean)
    return Path(subprocess.run(["dotnet", "msbuild", str(ROOT / PROGRAM), *given, "-getProperty:TargetPath"], check=True, capture_output=True, text=True, env=clean).stdout.strip())


def group(reason):
    while m := re.match(r"^the field \S+ \((.*)\)$", reason):
        reason = m.group(1)
    reason = re.sub(r"^the field \S+", "the field F", reason)
    reason = re.sub(r"the missing assembly .*", "the missing assembly", reason)
    reason = re.sub(r"the instruction (\S+)", r"instr \1", reason)
    return next(key for key, _, pattern in REASONS if re.search(pattern, reason))


def sums(report, number, of, unreadable=()):
    """How many methods of a report have each answer, and what is wrong with it. Each method begins once, and its one answer stands behind that. The first line says which part it is, and how many methods that has."""
    counted, seen, begun, faults = {"methods": 0} | {kind: 0 for kind in KINDS} | {"refused": Counter()}, set(), None, []
    first, *lines = report.read_bytes().decode("utf-8", "replace").replace("\r\n", "\n").split("\n")
    about = re.fullmatch(r"about\tcount\t\S+ (\d+) (\d+)\t(\d+)", first, re.ASCII)
    if not about or lines[-1:] != [""]:
        return counted, [f"{report.stem}: it does not say what it is about, or ends in the middle of a line"]
    if (int(about[1]), int(about[2])) != (number, of):
        return counted, [f"{report.stem}: it is part {about[1]} of {about[2]}, and not {number} of {of}"]
    for line in lines[:-1]:
        kind, method, *cells = [*line.split("\t"), ""]
        begins = kind == "begin"
        if len(cells) != (1 if begins else 4) or (begun is not None or method in seen if begins else method != begun):
            return counted, [*faults, f"{report.stem}: a method has not one start and one answer behind that, at {line[:200]!r}"]
        begun = method if begins else None
        seen.add(method)
        counted["methods"] += not begins
        if kind == "Refused" and re.search(UNREADABLE, cells[2]) and method not in unreadable:
            faults.append(f"{report.stem}: {method}, and the list does not say so: {cells[2]}"[:400])
        elif kind == "Refused":
            counted["refused"][group(cells[2])] += 1
        elif kind in OUTCOMES:
            counted[OUTCOMES[kind]] += 1
        elif not begins:
            faults.append(f"{report.stem}: {method} {cells[2]}"[:400].rstrip())
    if begun is not None:
        faults.append(f"{report.stem}: {begun} has no answer")
    elif counted["methods"] != int(about[3]):
        faults.append(f"{report.stem}: {counted['methods']:,} methods have an answer, and the part has {int(about[3]):,}")
    return counted, faults


def ask(program, place, report, number, of, unreadable=()):
    """Counts one part of a library in a process of its own. When a method takes the process with it, the next process says so in the report and goes on behind it. Such an end is a fault in any case, also when no
    method was in the middle of it."""
    command = ["dotnet", str(program), "count", str(place[0]), str(place[1]), str(report), str(number), str(of)]
    ended = []
    while True:
        before = report.stat().st_size if report.exists() else -1
        # One thread each, because there are as many processes as processors.
        run = subprocess.run(command, capture_output=True, text=True, errors="replace", env={**os.environ, "DOTNET_PROCESSOR_COUNT": "1", "DOTNET_TieredPGO": "0"})
        if run.returncode in (0, 1):
            break
        ended.append(f"{report.stem}: the program that counts ended with {run.returncode}: {run.stderr.strip()[-400:]}")
        if not report.exists() or report.stat().st_size == before:
            raise Unfit(f"{report.stem}: the program that counts does not run: {run.stderr.strip()[-400:]}")
    counted, faults = sums(report, number, of, unreadable) if report.exists() else ({}, [])
    return counted, faults or ([f"{report.stem}: {run.stderr.strip()[-400:]}"] if run.returncode else ended)


def count(listed, part, parts, cache, reports, jobs):
    """Counts every one of `parts` pieces, beginning with `part`, and gives back the sums of each, with what was counted."""
    made_from = counted_from(ROOT)
    program = build(made_from["lean"])
    with tempfile.TemporaryDirectory(prefix="diesis-count-") as folder:
        places = lay_out(listed, Path(folder), cache, {library["name"] for library in listed["libraries"]})
        places[KERNEL][0].parent.mkdir()
        shutil.copy(program.with_name(f"{KERNEL}.dll"), places[KERNEL][0])
        # A build in the meantime would change the program under the processes that count.
        program = shutil.copytree(program.parent, Path(folder) / "program") / program.name
        if counted_from(ROOT) != made_from:
            raise Unfit("the sources were changed while the program was built. Count again")
        pieces = []
        for name, place in places.items():
            size = place[0].stat().st_size
            of = -(-size // BYTES_IN_A_PART)
            pieces += [(-size / of, name, number, of) for number in range(of)]
        pieces = sorted(pieces)[part - 1::parts]
        reports = reports or Path(folder) / "reports"
        reports.mkdir(parents=True, exist_ok=True)
        unreadable = {library["name"]: library.get("unreadable", ()) for library in listed["libraries"]}
        with ThreadPoolExecutor(jobs) as pool:
            answers = list(pool.map(lambda piece: ask(program, places[piece[1]], reports / f"{piece[1]}.{piece[2] + 1}-of-{piece[3]}.tsv", piece[2], piece[3], unreadable.get(piece[1], ())), pieces))
    if faults := [fault for _, found in answers for fault in found]:
        raise Unfit("the translator gave no answer, which is a fault of ours and no method without a model:\n  " + "\n  ".join(faults))
    return {"counted from": made_from, "pieces": [{"library": name, "part": number + 1, "of": of, **counted} for (_, name, number, of), (counted, _) in zip(pieces, answers)]}


def together(tallies, listed, now):
    """The sums of each library from those of its parts. Each part is there once, and all are of what is here now."""
    found, whole = defaultdict(list), {}
    for tally in tallies:
        fits(TALLY, tally, "the sums of a part")
        if others := [name for name in now if tally["counted from"][name] != now[name]]:
            raise Unfit(f"a part was not counted from what is here now. Another one is: {', '.join(others)}")
        for piece in tally["pieces"]:
            if (answered := sum(piece[kind] for kind in KINDS if kind != "refused") + sum(piece["refused"].values())) != piece["methods"]:
                raise Unfit(f"{piece['library']}, part {piece['part']}: {answered:,} methods have an answer, and the part has {piece['methods']:,}")
            found[piece["library"]].append(piece)
    for name in [*(library["name"] for library in listed["libraries"]), KERNEL]:
        parts = found.pop(name, [])
        if not parts or sorted(piece["part"] for piece in parts) != list(range(1, parts[0]["of"] + 1)) or len({piece["of"] for piece in parts}) != 1:
            raise Unfit(f"{name} was not counted once as a whole")
        refused = sum((Counter(piece["refused"]) for piece in parts), Counter())
        whole[name] = {kind: sum(piece[kind] for piece in parts) for kind in KINDS if kind != "refused"} | {"refused": dict(sorted(refused.items()))}
    if found:
        raise Unfit(f"{LIST} does not have {', '.join(found)}")
    return whole


# What we keep of it

def models(row):
    return sum(row[kind] for kind in WITH_MODEL)


def methods(row):
    return models(row) + row["generic"] + row["refused"]


def total(data):
    return {kind: sum(row[kind] for row in data["libraries"].values()) for kind in KINDS}


def keep(whole, listed, before, version, counted, made_from):
    reasons = sum((Counter(row["refused"]) for name, row in whole.items() if name != KERNEL), Counter())
    flat = {name: {**row, "refused": sum(row["refused"].values())} for name, row in whole.items()}
    versions = {library["name"]: library["version"] if "version" in library else library["from"].split()[1] for library in listed["libraries"]}
    new = {"version": version, "counted": counted, "counted from": made_from, "libraries": {name: {"version": versions[name], **flat[name]} for name in versions}, "reasons": {key: reasons[key] for key, *_ in REASONS},
           "kernel": flat[KERNEL]}
    number = models(total(new))
    earlier = [row for row in before["history"] if row["version"] != version]
    return {**new, "history": [*earlier, {"version": version, "date": counted, "models": number}], "by hand": before["by hand"]}


def checked(data, before=None):
    """The data, when it has the form that the pages need and its numbers fit together. With `before`, also when nothing was changed but the count."""
    fits(FORM, data, DATA)
    if not data["libraries"] or not data["history"]:
        raise Unfit(f"{DATA} has no library or no version")
    for text in (data["counted"], data["by hand"]["proofs about the kernel"]["date"], *(row["date"] for row in data["history"])):
        day(text)
    sums, last = total(data), data["history"][-1]
    if sum(data["reasons"].values()) != sums["refused"]:
        raise Unfit(f"the reasons add up to {sum(data['reasons'].values()):,}, and {sums['refused']:,} methods are refused")
    order = [tuple(int(n) for n in row["version"].split(".")) for row in data["history"]]
    if order != sorted(set(order)) or last != {"version": data["version"], "date": data["counted"], "models": models(sums)}:
        raise Unfit(f"the history ends with {last['models']:,} models for {last['version']} on {last['date']}, and the libraries of {data['version']} have {models(sums):,}, counted on {data['counted']}")
    if before is not None:
        if data["by hand"] != before["by hand"] or [row for row in before["history"] if row["version"] != data["version"]] != data["history"][:-1]:
            raise Unfit("a count changes nothing that a person wrote, and no earlier version")
        same = lambda count: [(name, row["version"], methods(row), row["generic"]) for name, row in count["libraries"].items()]
        if before["libraries"] and same(data) != same(before):
            raise Unfit(f"the libraries have other methods than in the count before, and the earlier versions cannot stand beside this one. Take those out of 'history' in {DATA}, and all of 'libraries'")
    return data


# The words around it

def in_page(data, picture):
    """Each part of the progress report that is written here, by the name in its marks."""
    sums, rows, kernel, hand = total(data), data["libraries"], data["kernel"], data["by hand"]
    whole, generic, with_model = methods(sums), sums["generic"], models(sums)
    yield "the count", f"""<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../docs/images/progress-dark.svg">
  <img alt="{picture['progress_said'](data)}" src="../../docs/images/progress-light.svg" width="816">
</picture>

| Version | Date | Methods with a model | Of all {whole:,} | Without the generic ones |
|---|---|---:|---:|---:|
""" + "".join(f"| {row['version']} | {day(row['date'])} | {row['models']:,} | {share(row['models'], whole, 1)} | {share(row['models'], whole - generic, 1)} |\n" for row in data["history"]) + f"""
Last counted for version {data['version']}, on {day(data['counted'])}.

- {generic:,} of the methods are generic: they or their type have a type parameter, as `Max<T>` has. Diesis reads these for one concrete type at a time, such as `Max<int>`, and
  the count asks for none. They count as not read, and the last column leaves them out.
- {sums['condition']:,} of the {with_model:,} have a model under a condition that Diesis names, such as that two arrays are not the same one.
"""
    proofs = hand["proofs about the kernel"]
    yield "our own kernel", f"""<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../docs/images/kernel-dark.svg">
  <img alt="{picture['kernel_said'](data)}" src="../../docs/images/kernel-light.svg" width="816">
</picture>

| | Methods | Counted on |
|---|---:|---|
| `{KERNEL}`, all methods that a person wrote | {methods(kernel):,} | {day(data['counted'])} |
| Have a model | {models(kernel):,} | {day(data['counted'])} |
| Have a proof about their answers | {proofs['methods']:,} | {day(proofs['date'])} |

The count is for the kernel of version {data['version']}, built for Lean {data['counted from']['lean']}. {kernel['condition']:,} of the {models(kernel):,} have a model under a condition. The {spelled(proofs['methods'])} are in
[{spelled(proofs['proofs'])} proofs about Diesis itself](../kernel/README.md).
"""
    titles = {key: title for key, title, _ in REASONS}
    yield "what stops them", f"""The first thing that Diesis met and cannot read, for the {whole - generic - with_model:,} methods that are not generic and have no model. Many of them hold more than one
such thing, so a step that removes one reason gives fewer models than the number beside it.

| Reason | Methods |
|---|---:|
""" + "".join(f"| {titles[key]} | {n:,} |\n" for key, n in sorted(data["reasons"].items(), key=lambda row: (row[0] == "other", -row[1], row[0])))
    run = hand["runs beside .NET"]
    first, *others = run["runs"]
    different = lambda n: "no answer was different" if n == 0 else f"{n:,} answers were different"
    yield "the runs beside .NET", f"""In the last such run these were {first['methods']:,} methods of {run['libraries']} of the libraries, with {first['inputs']:,} inputs, and {different(first['different'])}. That run was made with
version {run['version']} on .NET {first['dotnet']}.""" + "".join(
        f" On .NET {other['dotnet']} it was {other['methods']:,} methods with {other['inputs']:,} inputs, and {'no difference either' if other['different'] == 0 else different(other['different'])}." for other in others) + " [`Diesis.Proving.Agreement`](../Diesis.Proving.Agreement) makes such runs.\n"
    ours = lambda row: methods(row) - row["generic"]
    yield "the libraries", f"""<details>
<summary><b>All {len(rows)} libraries</b></summary>
<br>

The share is of the methods that are not generic.

| Library | Version | Methods | With a model | Generic | Share |
|---|---|---:|---:|---:|---:|
""" + "".join(f"| {name} | {row['version']} | {methods(row):,} | {models(row):,} | {row['generic']:,} | {share(models(row), ours(row))} |\n"
              for name, row in sorted(rows.items(), key=lambda item: (-models(item[1]) / max(1, ours(item[1])), item[0].lower()))) + "\n</details>\n"


def between(name, text, start, end, new):
    """The text with what stands between two marks replaced. Each mark is there once, or nobody knows where the new words belong."""
    if text.count(start) != 1 or text.count(end) != 1 or text.index(start) > text.index(end):
        raise Unfit(f"{name}: the place for what is written here is not marked once, by {start.strip()!r} and {end.strip()!r}")
    return text[:text.index(start) + len(start)] + new + text[text.index(end):]


def once(name, text, pattern, new):
    text, n = re.subn(pattern, lambda m: new, text)
    if n != 1:
        raise Unfit(f"{name}: {pattern!r} is there {n} times, and not once")
    return text


def numbers_by_a_person(text):
    """The numbers in what a person wrote, on one line: outside of the marks, and no part of a version, a date, a link, a name or code."""
    for pattern in (r"`[^`]*`", r"<[^>]*>", r"\[\d+\]\([^)]*\)", r"\]\([^)]*\)", r"\b\d{1,2} (January|February|March|April|May|June|July|August|September|October|November|December)( 20\d\d)?",
                    r"\b\d+(\.\d+){2,}", r"\.NET \d+(\.\d+)?", r"\bLean \d+(\.\d+)*", r"\bSHA-\d+"):
        text = re.sub(pattern, " ", text)
    return re.findall(r"(?<![\w.])\d+(?:,\d{3})*(?:\.\d+)?(?: %)?", text)


def by_a_person(text):
    """What a person wrote on a page, on one line."""
    return re.sub(r"<!-- ([^:]+): written by proving/scripts/count-models\.py -->.*?<!-- end of \1 -->", " ", " ".join(text.split()))


def true_numbers(data):
    """Every number that the figures have, so that a sentence of a person may name it."""
    sums, history, kernel, hand = total(data), data["history"], data["kernel"], data["by hand"]
    known = {*sums.values(), models(sums), methods(sums), methods(sums) - sums["generic"], len(data["libraries"]), *data["reasons"].values(),
             *kernel.values(), models(kernel), methods(kernel), hand["proofs about the kernel"]["methods"], hand["proofs about the kernel"]["proofs"]}
    known |= {row["models"] for row in history} | {abs(a["models"] - b["models"]) for a, b in zip(history, history[1:])}
    return {f"{n:,}" for n in known}


def check_sentences(data, texts):
    """Whether each number of a person is true. `texts` has what a person wrote on each page."""
    for noted in data["by hand"]["sentences"]:
        # Somebody counted this for one version, and wrote down the words. They are true as long as that count stands, and only these words are.
        if {"version": noted["version"], "models": noted["models"]} not in [{"version": row["version"], "models": row["models"]} for row in data["history"]]:
            continue
        if sum(text.count(noted["words"]) for text in texts.values()) != 1:
            raise Unfit(f"{DATA} has the words {noted['words']!r} for version {noted['version']}, and no page has them once. Change them there too")
        texts = {name: text.replace(noted["words"], " ") for name, text in texts.items()}
    known = true_numbers(data)
    for name, text in texts.items():
        if unknown := [n for n in numbers_by_a_person(text) if n not in known]:
            raise Unfit(f"{name}: a sentence that a person wrote names {', '.join(unknown)}, and the count does not have that any more. Change the sentence, or write its words into 'by hand' in {DATA}, with the count that they are true for")


def pages(root, data):
    """Each page with numbers of the count, as it should be. Nothing is written here."""
    read = lambda name: (root / name).read_text(encoding="utf-8")
    checked(data)
    picture = runpy.run_path(str(root / DRAW))
    page = read(PAGE)
    for name, text in in_page(data, picture):
        page = between(PAGE, page, BEGIN.format(name), END.format(name), text)
    proofs = data["by hand"]["proofs about the kernel"]
    readme = read(README)
    readme = once(README, readme, r"Methods with a model, of [\d,]+ in [^\"]*", picture["progress_said"](data))
    readme = once(README, readme, r"Of the [\d,]+ methods of Diesis's own kernel[^\"]*", picture["kernel_said"](data))
    readme = once(README, readme, r"This is how far we are, in \d+ public \.NET libraries:", f"This is how far we are, in {len(data['libraries'])} public .NET libraries:")
    readme = once(README, readme, r"\[\w+ small calculations\]\(proving/kernel/README\.md\) in \w+ methods", f"[{spelled(proofs['proofs'])} small calculations](proving/kernel/README.md) in {spelled(proofs['methods'])} methods")
    about = readme[readme.index('<a id="what-it-can-read"></a>'):readme.index('<a id="bugs-found-with-diesis"></a>')] + readme[readme.index('<a id="know-thyself"></a>'):readme.index("## Check a Lean project")]
    check_sentences(data, {PAGE: by_a_person(page), README: by_a_person(about)})
    yield PAGE, page
    yield README, readme


def write(root, data):
    """Writes the data, the pages and the pictures. All of them are made before the first one is written."""
    text = json.dumps(data, indent=1, ensure_ascii=False) + "\n"
    made = [(DATA, text), *pages(root, data)]
    made += [(f"docs/images/{name}", drawn) for name, drawn in runpy.run_path(str(root / DRAW))["pictures"](data)]
    changed = [(name, text) for name, text in made if not (root / name).exists() or (root / name).read_text(encoding="utf-8") != text]
    for name, text in changed:
        (root / name).write_text(text, encoding="utf-8", newline="\n")
    return [name for name, _ in changed]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--offline", action="store_true", help="count nothing")
    parser.add_argument("--again", action="store_true", help="replace the numbers of this version")
    parser.add_argument("--due", action="store_true", help="only say whether this was counted")
    parser.add_argument("--pin", action="store_true", help="bring proving/libraries.json up to date")
    parser.add_argument("--part", default="1/1", help="count only a part, such as 2/4")
    parser.add_argument("--tally", type=Path, help="write only the sums of the part into this file")
    parser.add_argument("--tallies", type=Path, nargs="+", help="the sums of all parts, in place of a count")
    parser.add_argument("--data", type=Path, help="write only the new progress.json, and into this file")
    parser.add_argument("--take", type=Path, help="a new progress.json from elsewhere")
    parser.add_argument("--reports", type=Path, help="keep the answer for each method in this folder, and go on with those that are there")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "diesis-libraries", help="where the downloads stay")
    parser.add_argument("--jobs", type=int, default=len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count(), help="how many processes count side by side")
    given = parser.parse_args()
    try:
        listed = load((ROOT / LIST).read_text(encoding="utf-8"))
        if given.pin:
            (ROOT / LIST).write_text(pin(listed, given.cache), encoding="utf-8", newline="\n")
            return 0
        part, parts = (int(n) for n in held(r"[1-9]\d*/[1-9]\d*", given.part).split("/"))
        if given.tally:
            given.tally.write_text(json.dumps(count(listed, part, parts, given.cache, given.reports, given.jobs), indent=1) + "\n", encoding="utf-8")
            return 0
        data = load((ROOT / DATA).read_text(encoding="utf-8"))
        if given.due:
            # After a change of the list nothing is left of the count before.
            print("\n".join(due(ROOT, checked(data)) if data["libraries"] else ["no library is counted yet"]) or "This was counted.")
            return 0
        if given.take:
            data = checked(load(given.take.read_text(encoding="utf-8")), data)
            if others := due(ROOT, data):
                raise Unfit(f"{given.take} is no count of what is here: {'; '.join(others)}")
        elif not given.offline:
            version = version_of(ROOT)
            if version == data["version"] and not given.again:
                raise Unfit(f"{version} has its numbers already. Give the project files the next version first, or say --again to replace them")
            if parts != 1:
                raise Unfit("a part alone is no count. Write its sums with --tally")
            tallies = [load(file.read_text(encoding="utf-8")) for file in given.tallies] if given.tallies else [count(listed, 1, 1, given.cache, given.reports, given.jobs)]
            now = counted_from(ROOT)
            data = checked(keep(together(tallies, listed, now), listed, data, version, date.today().isoformat(), now), data)
        if given.data:
            given.data.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
            return 0
        changed = write(ROOT, data)
    except (Unfit, KeyError, TypeError, OSError, ValueError, subprocess.CalledProcessError, zipfile.BadZipFile) as fault:
        print(f"Nothing was written: {type(fault).__name__}: {fault}", file=sys.stderr)
        return 1
    print("Changed: " + ", ".join(changed) if changed else "Nothing to change.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
