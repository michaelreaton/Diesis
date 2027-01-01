#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Checks what we report about ourselves: how much C# Diesis reads, how far it is with its own kernel, what became of the bugs that it found, and its place in the Arena.

  python3 scripts/check-reports.py              The README, proving/docs/progress.md, proving/docs/bugs-found.md and docs/images say the same, and the
                                                pictures are those that draw.py makes. The count of models is that of proving/docs/progress.json, the figures of the Arena
                                                are those of docs/images/arena.json, and every example names the version of the project files. CI runs this for every change.
  python3 scripts/check-reports.py --release    Also: they were brought up to date for the version in the project files, and the models were counted from the sources
                                                that are here. The workflow that publishes the packages runs this first, so a release with an old report does not go out.

It cannot know whether a number is right. CONTRIBUTING.md says how to count and where to look."""
import argparse
import json
import re
import runpy
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
README, PROGRESS, BUGS, DRAW = "README.md", "proving/docs/progress.md", "proving/docs/bugs-found.md", "docs/images/draw.py"
COUNT = "proving/docs/progress.json"
PROJECTS = ("src/Diesis.Cli/Diesis.Cli.csproj", "src/Diesis.Tool/Diesis.Tool.csproj", "src/Diesis.Kernel/Diesis.Kernel.csproj", "proving/Diesis.Proving/Diesis.Proving.csproj")
WORDS = ("no one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen twenty").split()
STATES = ("open", "confirmed", "repaired", "released", "declined")


def number(word):
    return WORDS.index(word.lower()) if word.lower() in WORDS else int(word.replace(",", ""))


def states_of(bugs):
    """The state of each report, in the order of the page. A report is a line of a table whose second column has a link."""
    found = []
    for line in bugs.splitlines():
        cells = [cell.strip() for cell in line.strip().strip("|").split(" | ")]
        if line.startswith("| ") and len(cells) == 4 and "](https://" in cells[1]:
            state = re.match(r"\[?(\w+)", cells[3])
            found.append(state.group(1) if state else cells[3])
    return found


def spelled(n):
    return WORDS[n] if 0 < n < len(WORDS) else f"{n:,}"


def with_numbers(text, bugs):
    """The text with its sentences about the number of reports as the tables of the page have it. Words that are not there stay away: check_bugs says what is missing."""
    states = states_of(bugs)
    proposed = sum("is proposed" in line or "are proposed" in line for line in bugs.splitlines() if re.match(r"\| .* \| open\b[^|]*\|$", line))
    released, repaired, confirmed = states.count("released"), states.count("released") + states.count("repaired"), states.count("confirmed")
    be, others = (lambda n: "is" if n == 1 else "are"), len(states) - repaired - confirmed
    text = re.sub(r"there are \w+ reports\. \w+ (?:is|are) repaired, \w+ of them in a version that is out, and \w+ more (?:is|are) confirmed\. For \w+ of the other \w+, somebody",
                  f"there are {spelled(len(states)) if len(states) < 13 else len(states)} reports. {spelled(repaired).capitalize()} {be(repaired)} repaired, {spelled(released)} of them in a version that is out, and "
                  f"{spelled(confirmed)} more {be(confirmed)} confirmed. For {spelled(proposed)} of the other {spelled(others)}, somebody", text)
    return re.sub(r"(\[All )\w+( reports, and what became of them\]\(proving/docs/bugs-found\.md\).*?)\w+ (?:is|are)(\s+repaired)",
                  lambda m: f"{m[1]}{len(states)}{m[2]}{spelled(repaired).capitalize()} {be(repaired)}{m[3]}", text, flags=re.S)


def check_bugs(bugs, readme):
    states = states_of(bugs)
    for state in states:
        if state not in STATES:
            yield f"{BUGS}: '{state}' is no state of a report"
    released, repaired = states.count("released"), states.count("released") + states.count("repaired")
    said = re.search(r"there are (\w+) reports\. (\w+) (?:is|are) repaired, (\w+) of them in a version that is out, and (\w+) more (?:is|are) confirmed", bugs)
    if said is None:
        yield f"{BUGS}: the sentence with the numbers has another form"
    elif [number(w) for w in said.groups()] != [len(states), repaired, released, states.count("confirmed")]:
        yield f"{BUGS}: says '{said.group(0)}', and the tables have {len(states)}, {repaired}, {released} and {states.count('confirmed')}"
    elif with_numbers(bugs, bugs) != bugs:
        yield f"{BUGS}: the sentence about proposed repairs has other numbers than the tables"
    said = re.search(r"\[All (\w+) reports, and what became of them\]\(proving/docs/bugs-found\.md\).*?(\w+) (?:is|are)\s+repaired", readme, re.S)
    if said is None:
        yield f"{README}: the sentence about the reports has another form"
    elif [number(w) for w in said.groups()] != [len(states), repaired]:
        yield f"{README}: says {said.group(1)} reports and {said.group(2)} repaired, and the list has {len(states)} and {repaired}"


def check_progress(progress, readme, draw):
    whole, models, kernel, steps = draw["METHODS"], draw["MODELS"], draw["KERNEL"], draw["KERNEL_STEPS"]
    rows = {m.group(1): number(m.group(2)) for m in re.finditer(r"^\| (\d+\.\d+\.\d+) \| [^|]+ \| ([\d,]+) \|", progress, re.M)}
    for version, count, share in re.findall(r"^\| (\d+\.\d+\.\d+) \| [^|]+ \| ([\d,]+) \| ([\d.]+) % \|", progress, re.M):
        if share != f"{100 * number(count) / whole:.1f}":
            yield f"{PROGRESS}: says {share} % for {version}, and {count} of {whole:,} are {100 * number(count) / whole:.1f} %"
    for version, _, count in models:
        if rows.get(version) != count:
            yield f"{PROGRESS}: has {rows.get(version)} for {version}, and the picture {count}"
    if rows and list(rows)[-1] != models[-1][0]:
        yield f"{DRAW}: the last version of the picture is {models[-1][0]}, and that of the table {list(rows)[-1]}"
    table = [[number(c) for c in m.groups()] for m in re.finditer(r"^\| [^|]+ \| [^|]+ \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \| \d+ % \|$", progress, re.M)]
    if [sum(row[i] for row in table) for i in (0, 1)] != [whole, models[-1][2]]:
        yield f"{PROGRESS}: the libraries add up to {sum(r[0] for r in table):,} methods and {sum(r[1] for r in table):,} models, and not to {whole:,} and {models[-1][2]:,}"
    for name, text in ((README, readme), (PROGRESS, progress)):
        for version, _, count in models:
            if not re.search(rf"Version {re.escape(version)}[^:\"]*: {count:,}, {100 * count / whole:.0f} %\.", text):
                yield f"{name}: the words for the picture of all libraries lack '{count:,}, {100 * count / whole:.0f} %' for version {version}"
        if f"Of the {kernel:,} methods of Diesis's own kernel, " + f"{steps[0][2]:,} have a model in Lean, {100 * steps[0][2] / kernel:.0f} %" not in text or f" {steps[1][2]:,} have a proof" not in text:
            yield f"{name}: the words for the picture of our own kernel lack {kernel:,}, {steps[0][2]:,} or {steps[1][2]:,}"


def check_count(root):
    """The pages with the count of models say what proving/docs/progress.json has, in the words of count-models.py, and no sentence beside them has a number that it does not have."""
    count = runpy.run_path(str(ROOT / "proving/scripts/count-models.py"))
    try:
        for name, text in count["pages"](root, json.loads((root / COUNT).read_text(encoding="utf-8"))):
            if (root / name).read_text(encoding="utf-8") != text:
                yield f"{name}: does not say what {COUNT} has. Run python3 proving/scripts/count-models.py --offline"
    except count["Unfit"] as fault:
        yield str(fault)


def check_counted(root):
    """The numbers are those of the sources that are here, and not of an earlier state of them."""
    count = runpy.run_path(str(ROOT / "proving/scripts/count-models.py"))
    try:
        for other in count["due"](root, json.loads((root / COUNT).read_text(encoding="utf-8"))):
            yield f"{COUNT}: {other}. The workflow publish-count.yml counts again"
    except (count["Unfit"], subprocess.CalledProcessError) as fault:
        yield f"{COUNT}: nobody can say whether it was counted from what is here: {fault}"


def check_arena(root):
    """The pages with figures of the Arena say what docs/images/arena.json has, in the words of update-reports.py."""
    update = runpy.run_path(str(ROOT / "scripts/update-reports.py"))
    try:
        for name, text in update["arena_pages"](root, json.loads((root / update["ARENA"]).read_text(encoding="utf-8"))):
            if (root / name).read_text(encoding="utf-8") != text:
                yield f"{name}: does not say what {update['ARENA']} has. Run python3 scripts/update-reports.py --offline"
    except update["Unfit"] as fault:
        yield str(fault)


def check_version(root, version):
    update = runpy.run_path(str(ROOT / "scripts/update-reports.py"))
    try:
        for name, text in update["version_pages"](root, version):
            if (root / name).read_text(encoding="utf-8") != text:
                yield f"{name}: names another version than {version}. Run python3 scripts/update-reports.py --version {version}"
    except update["Unfit"] as fault:
        yield str(fault)


def check_pictures(root, draw):
    for name, text in draw["pictures"]():
        path = root / "docs/images" / name
        if not path.exists() or path.read_text(encoding="utf-8") != text:
            yield f"docs/images/{name}: is not what draw.py makes. Run python3 {DRAW}"


def check_release(version, progress, bugs, readme, draw):
    if not re.search(rf"^Last counted for version {re.escape(version)}, on \d+ \w+ \d{{4}}\.$", progress, re.M):
        yield f"{PROGRESS}: was not counted for {version}. It has to say 'Last counted for version {version}, on ...'"
    if not re.search(rf"^Last looked at for version {re.escape(version)}, on \d+ \w+ \d{{4}}\.$", bugs, re.M):
        yield f"{BUGS}: nobody looked at the reports for {version}. It has to say 'Last looked at for version {version}, on ...'"
    if draw["MODELS"][-1][0] != version:
        yield f"{DRAW}: the picture ends with {draw['MODELS'][-1][0]}, and not with {version}"
    for name, text in ((README, readme), (PROGRESS, progress), (DRAW, repr(draw["MODELS"]))):
        if "not released yet" in text:
            yield f"{name}: still says 'not released yet'"


def check(root, release=False):
    def read(name):
        return (root / name).read_text(encoding="utf-8")

    progress, bugs, readme, draw = read(PROGRESS), read(BUGS), read(README), runpy.run_path(str(root / DRAW))
    yield from check_bugs(bugs, readme)
    yield from check_progress(progress, readme, draw)
    yield from check_count(root)
    yield from check_pictures(root, draw)
    yield from check_arena(root)
    versions = {re.search(r"<Version>(.*?)</Version>", read(p)).group(1) for p in PROJECTS}
    if len(versions) != 1:
        yield f"the project files have different versions: {', '.join(sorted(versions))}"
    else:
        version, = versions
        yield from check_version(root, version)
        if release:
            yield from check_release(version, progress, bugs, readme, draw)
            yield from check_counted(root)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--release", action="store_true", help="also ask whether the reports are for the version in the project files")
    wrong = list(check(ROOT, parser.parse_args().release))
    print("\n".join(wrong) if wrong else "The reports agree.")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
