#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Writes the numbers that grow old by themselves into the README and the other pages.

  python3 scripts/update-reports.py                   Asks the Lean Kernel Arena for its newest results and writes them. The workflow publish-reports.yml does this twice a day.
  python3 scripts/update-reports.py --results FILE    The same with a results.json that is here already.
  python3 scripts/update-reports.py --version 2.3.0   Calls this version so in the project files and in every example that names a release.
  python3 scripts/update-reports.py --offline         Writes the pages again from docs/images/arena.json, after a change of the words below.

The figures of the Arena are in docs/images/arena.json, and the words around them are here. So nobody has to copy a number, and check-reports.py can tell whether a page
says what the figures say. When the Arena says something that these words do not fit, such as a wrong verdict, nothing is written and the exit status is 1."""
import argparse
import json
import re
import runpy
import sys
import urllib.request
from collections import Counter
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS = "https://arena.lean-lang.org/results.json"
ARENA, DRAW = "docs/images/arena.json", "docs/images/draw.py"
PROJECTS = ("src/Diesis.Cli/Diesis.Cli.csproj", "src/Diesis.Tool/Diesis.Tool.csproj", "src/Diesis.Kernel/Diesis.Kernel.csproj", "proving/Diesis.Proving/Diesis.Proving.csproj")
OURS, LEANS = "diesis", "official"  # as the Arena calls them
WORKLOADS = (("Init.Prelude", "init-prelude"), ("Init", "init"), ("Mathlib", "mathlib"))
SHOWN = 6
LIMITS = {"instructions": (10**6, 10**16), "wall_time": (0.001, 10**6), "cpu_time": (0.001, 10**7), "max_rss": (2**20, 2**45)}  # beyond these, a figure is a mistake
NAME, VERSION, JOB = r"[A-Za-z0-9][A-Za-z0-9._-]{0,40}", r"\d+\.\d+\.\d+", r"https://github\.com/leanprover/lean-kernel-arena/actions/runs/\d+(/job/\d+)?"
WORDS = "no one two three four five six seven eight nine ten eleven twelve".split()
BEGIN, END = "<!-- {}: written by scripts/update-reports.py -->\n", "<!-- end of {} -->\n"


class Unfit(Exception):
    """The Arena says something for which there are no words here, so a person has to look."""


def held(pattern, value):
    """What comes from elsewhere goes into our pages only in the form that we expect."""
    if not re.fullmatch(pattern, str(value)):
        raise Unfit(f"{str(value)[:80]!r} has another form than {pattern}")
    return str(value)


def word(n):
    return WORDS[n] if n < len(WORDS) else f"{n:,}"


def ordinal(n):
    return f"{n}{'th' if 10 <= n % 100 <= 20 else {1: 'st', 2: 'nd', 3: 'rd'}.get(n % 10, 'th')}"


def day(date, year=True):
    d = datetime.strptime(date, "%Y-%m-%d")
    return f"{d.day} {d:%B}" + (f" {d.year}" if year else "")


# What we keep of the results

def rank(results):
    """The order of the leaderboard, as lka.py of the Arena sorts it: wrongly accepted, then wrongly rejected, then the instructions for Mathlib, then how many tests have no verdict."""
    expected = {test["name"]: test["outcome"] for test in results["tests"]}
    rows = {checker["name"]: {} for checker in results["checkers"]}
    for result in results["results"]:
        if result["checker"] in rows and result["test"] in expected:
            if result["test"] in rows[result["checker"]]:
                raise Unfit(f"{str(result['checker'])[:80]!r} has two answers to {str(result['test'])[:80]!r}")
            rows[result["checker"]][result["test"]] = result
    if missing := [(name, test) for name, answers in rows.items() for test in expected if test not in answers]:
        raise Unfit(f"{len(missing)} answers are missing, so nobody knows the order")

    def key(name):
        answers = rows[name]
        wrong = [sum(answers[test]["status"] == said for test, outcome in expected.items() if outcome == right) for right, said in (("reject", "accepted"), ("accept", "rejected"))]
        instructions = (answers["mathlib"].get("instructions") or 0) if answers["mathlib"]["status"] == "accepted" else 0
        return *wrong, instructions if instructions > 0 else float("inf"), sum(answer["status"] in ("declined", "error", "timeout") for answer in answers.values())

    return expected, rows, {name: key(name) for name in sorted(rows, key=key)}


def figure(result, name):
    value, (least, most) = result[name], LIMITS[name]
    if not isinstance(value, (int, float)) or not least <= value <= most:
        raise Unfit(f"{str(result['checker'])[:80]!r} has a figure for {result['test']} that cannot be: {name} {str(value)[:40]}")
    return value


def figures(result):
    return {"job": held(JOB, result["github_job_url"]), "date": held(r"\d{4}-\d\d-\d\d", result["date"][:10]), "instructions": int(figure(result, "instructions")),
            "wall": float(figure(result, "wall_time")), "cpu": float(figure(result, "cpu_time")), "memory": int(figure(result, "max_rss"))}


def lean_number(version):
    """4.39.0-nightly-2026-12-20 is newer than 4.38.0-rc1: the numbers decide, and what stands behind them does not."""
    return tuple(map(int, held(r"\d+\.\d+\.\d+(-[0-9a-z.-]{1,30})?", version).split("-")[0].split(".")))


def from_newer_lean(answer, lean_of):
    """A build of Diesis reads the exports of one version of Lean. To decline a test of a newer one is not a fault, if that is the only reason that Diesis gave. ExportReader.cs and CheckExport.cs write this line."""
    declined = [line for line in (answer.get("stdout") or "").splitlines() if line.startswith("DECLINED")]
    ours = held(r"\d+\.\d+\.\d+(-rc\d+)?", lean_of["mathlib"])
    line = rf"DECLINED  the export is in a format this checker does not read: BadHeader at line 1: Expected Lean {re.escape(ours)} \([0-9a-f]{{40}}\) with lean4export \d+\.\d+\.\d+\."
    return len(declined) == 1 and re.fullmatch(line, declined[0]) is not None and lean_number(lean_of[answer["test"]]) > lean_number(ours)


def keep(results, before):
    expected, rows, keys = rank(results)
    order, checkers = list(keys), {checker["name"]: checker for checker in results["checkers"]}
    if OURS not in rows or LEANS not in rows:
        raise Unfit(f"the results have no {OURS} or no {LEANS}")
    ours, place = rows[OURS], order.index(OURS) + 1
    lean_of = {test["name"]: test.get("lean_version") for test in results["tests"]}  # a few tests were not exported from Lean and name none
    for test, outcome in expected.items():
        if outcome not in ("accept", "reject", "either"):
            raise Unfit(f"{str(test)[:80]!r} expects {str(outcome)[:80]!r}, and nobody knows here what that is")
        status = ours.get(test, {}).get("status")
        if status == "declined" and test not in dict(WORKLOADS).values() and from_newer_lean(ours[test], lean_of):
            continue
        if status not in {"accept": ("accepted",), "reject": ("rejected",), "either": ("accepted", "rejected")}[outcome]:
            raise Unfit(f"Diesis answered {status} to {test}, where {outcome} is expected")
    if {(answer["checker_hash"], answer["checker_commit_date"]) for answer in ours.values()} != {(ours["mathlib"]["checker_hash"], checkers[OURS]["commit_date"])}:
        raise Unfit(f"not all answers of Diesis are those of version {checkers[OURS]['version']}")
    said = Counter((outcome, ours[test]["status"]) for test, outcome in expected.items())
    if said["accept", "accepted"] == 0 or said["reject", "rejected"] == 0:
        raise Unfit("the words expect that Diesis accepted something and rejected something")
    clean = [name for name in order if keys[name][:2] == (0, 0) and rows[name]["mathlib"]["status"] == "accepted" and (rows[name]["mathlib"]["wall_time"] or 0) > 0]
    faster = sorted((name for name in clean if rows[name]["mathlib"]["wall_time"] < ours["mathlib"]["wall_time"]), key=lambda name: rows[name]["mathlib"]["wall_time"])
    before_us = [keys[name][2] for name in order[:place - 1]]
    if order[:place] != clean[:place] or any(n >= keys[OURS][2] for n in before_us) or LEANS not in clean or rows[LEANS]["mathlib"]["test_hash"] != ours["mathlib"]["test_hash"]:
        raise Unfit("the order of the checkers, or the file that they read, is not as the words expect it")
    if int(checkers[OURS]["threads"]) < 2 or ours["mathlib"]["wall_time"] >= rows[LEANS]["mathlib"]["wall_time"]:
        raise Unfit("the words expect several workers, and that Lean's kernel takes longer")
    shown = [*order[:max(SHOWN, place)], *([LEANS] if order.index(LEANS) >= max(SHOWN, place) else [])]
    totals = re.search(r"^Checked\s+([\d,]+).*?^Assumed\s+([\d,]+).*?^Failed\s+([\d,]+).*?^Budget\s+([\d,]+)", ours["mathlib"]["stdout"], re.M | re.S)
    if totals is None or totals.group(3) != "0" or totals.group(4) != "0":
        raise Unfit("the last lines of Diesis about Mathlib have another form")
    new = {
        "results": held(r"\d{4}-\d\d-\d\d", results["meta"]["timestamp"][:10]), "run": held(JOB, results["meta"]["github_action_url"]), "checkers": len(order),
        "lean": held(r"[0-9a-z.-]{5,20}", lean_of["mathlib"]),
        "version": held(VERSION, checkers[OURS]["version"]), "workers": int(checkers[OURS]["threads"]), "place": place,
        "verdicts": {"accept": said["accept", "accepted"], "reject": said["reject", "rejected"], "either accepted": said["either", "accepted"], "either rejected": said["either", "rejected"]},
        "declined": {outcome: said[outcome, "declined"] for outcome in ("accept", "reject", "either")},
        "mathlib": {"checked": int(totals.group(1).replace(",", "")), "axioms": int(totals.group(2).replace(",", ""))},
        "workloads": {title: figures(ours[test]) for title, test in WORKLOADS},
        "table": [{"place": order.index(name) + 1, "name": held(NAME, name), "wrong": sum(keys[name][:2]), **({} if name == OURS else figures(rows[name]["mathlib"]))} for name in shown],
        "faster": [{"name": held(NAME, name), "job": held(JOB, rows[name]["mathlib"]["github_job_url"]), "wall": float(figure(rows[name]["mathlib"], "wall_time"))} for name in faster[:1]], "faster count": len(faster),
    }
    earlier = before.get("before")
    if before and before["version"] != new["version"]:
        earlier = {"version": before["version"], **before["workloads"]["Mathlib"]}
    return {**new, "before": earlier} if earlier else new


# The words around them

def billion(n):
    return f"{n / 1e9:,.2f} billion"


def size(n):
    return f"{n / 2**30:.2f} GiB" if n >= 2**30 else f"{n / 2**20:.1f} MiB"


def clock(seconds):
    return f"{seconds:.2f} s" if seconds >= 0.5 else f"{seconds * 1000:.0f} ms"


def rough(seconds):
    """Seconds for a sentence: whole ones, and a tenth where that is more than a tenth of the figure."""
    return f"{seconds:.0f}" if seconds >= 9.5 else f"{seconds:.1f}".removesuffix(".0")


def other(name):
    return "Lean’s kernel" if name == LEANS else name


def workloads(a):
    return "| Export | Retired instructions | Virtual CPU time | Wall time | Peak RSS |\n| --- | ---: | ---: | ---: | ---: |\n" + "".join(
        f"| {title} | {w['instructions']:,} | {clock(w['instructions'] / 6e9)} | {clock(w['wall'])} | {size(w['memory'])} |\n" for title, w in a["workloads"].items())


def ahead(a):
    first = {1: "No checker stands before it", 2: "The first one has no wrong verdict either and uses fewer instructions"}.get(
        a["place"], f"The first {word(a['place'] - 1)} have no wrong verdict either and use fewer instructions")
    n = a["faster count"]
    return f"{first}; by time on the clock, {word(n)} other checker{'' if n == 1 else 's'} without a wrong verdict {'is' if n == 1 else 'are'} faster."


def expected_ones(a):
    """How many of the tests with one right answer got it."""
    right, silent = a["verdicts"]["accept"] + a["verdicts"]["reject"], a["declined"]["accept"] + a["declined"]["reject"]
    return f"{right} of the {right + silent} tests that have one" if silent else f"all {right} tests that have one"


def newer(a):
    n = sum(a["declined"].values())
    return "" if n == 0 else f" It declined {word(n)} {'test from a version' if n == 1 else 'tests from versions'} of Lean newer than {a['lean']}."


def declines(a):
    n = sum(a["declined"].values())
    return "There were no declines or timeouts." if n == 0 else f"There were {word(n)} declines and no timeouts." if n > 1 else "There was one decline and no timeout."


def all_or(right, silent):
    return f"all {right}" if silent == 0 else f"{right} of the {right + silent}"


def in_readme(a):
    lean = next(row for row in a["table"] if row["name"] == LEANS)
    mathlib = a["workloads"]["Mathlib"]
    return f"""Both are official results of the [Lean Kernel Arena](https://arena.lean-lang.org/) for the same exported file, on
Lean {a['lean']} and the same type of machine{'' if lean['date'] == mathlib['date'] else ', from runs on different days'}:
[Diesis {a['version']}]({mathlib['job']}) on {day(mathlib['date'])},
[Lean's kernel]({lean['job']}) on {day(lean['date'])}.

In that Arena, **Diesis {a['version']} placed {ordinal(a['place'])} of {a['checkers']}** on {day(a['results'])} and gave the expected verdict on {expected_ones(a)}.{newer(a)}
{ahead(a)}
[The ranking and all figures](docs/arena.md)
"""


def shown(a):
    first = [row for row in a["table"] if row["place"] <= max(SHOWN, a["place"])]
    return "all checkers" if len(first) == a["checkers"] else f"the first {word(len(first))} places" + (" and Lean’s own kernel" if len(first) < len(a["table"]) else "")


def in_ranking(a):
    mathlib, earlier = a["workloads"]["Mathlib"], a.get("before")
    out = [f"""**Diesis {a['version']} placed {ordinal(a['place'])} of {a['checkers']}** in the [{day(a['results'])} Arena results]({a['run']}).
It gave the expected verdict on {expected_ones(a)}: it accepted
{all_or(a['verdicts']['accept'], a['declined']['accept'])} valid files and rejected {all_or(a['verdicts']['reject'], a['declined']['reject'])} invalid ones.{newer(a) or ' It declined none.'}
It checked Mathlib on Lean {a['lean']} in **{mathlib['wall']:.2f} seconds** using {word(a['workers'])} workers.

## Published Mathlib results

"""]
    if earlier:
        out.append(f"[Diesis {earlier['version']}]({earlier['job']}) used {billion(earlier['instructions'])} retired instructions on Mathlib, took "
                   f"{earlier['wall']:.2f} seconds and needed {size(earlier['memory'])}.\n\n")
    out.append("| Rank | Checker | Wrong verdicts | Retired instructions | Wall time | CPU time | Peak RSS |\n| ---: | --- | ---: | ---: | ---: | ---: | ---: |\n")
    for row in a["table"]:
        ours = row["name"] == OURS
        row = {**row, **mathlib} if ours else row
        bold, name = ("**" if ours else ""), (f"**Diesis {a['version']}**" if ours else other(row["name"]))
        out.append(f"| {row['place']} | [{name}]({row['job']}) | {row['wrong']} | {bold}{billion(row['instructions'])}{bold} | {bold}{row['wall']:.2f} s{bold} | {row['cpu']:.2f} s | {size(row['memory'])} |\n")
    out.append(f"""
The table shows {shown(a)}. The
[live leaderboard](https://arena.lean-lang.org/) ranks checkers by
wrongly accepted proofs, then by wrongly rejected ones, then by Mathlib
instructions. It converts the count to virtual CPU time at six billion instructions per second.
By wall time on Mathlib, Diesis is {ordinal(a['faster count'] + 1)} among those without a wrong verdict""")
    if a["faster"]:
        first = a["faster"][0]
        out.append(f", and\n[{other(first['name'])}]({first['job']}) is first, with {first['wall']:.2f} seconds.\n")
    else:
        out.append(".\n")
    out.append(f"""
## Diesis {a['version']} by workload

These [{word(a['workers'])}-worker measurements]({mathlib['job']})
include process startup. Wall time measures how long each check took.

{workloads(a)}
## Measured results

**Diesis {a['version']}** accepted {all_or(a['verdicts']['accept'], a['declined']['accept'])} valid inputs and rejected {all_or(a['verdicts']['reject'], a['declined']['reject'])} invalid
ones in the [published Arena results]({RESULTS}).
Of the {a['verdicts']['either accepted'] + a['verdicts']['either rejected'] + a['declined']['either']} cases where either verdict is allowed, it accepted {word(a['verdicts']['either accepted']) if a['verdicts']['either accepted'] else 'none'} and rejected
{word(a['verdicts']['either rejected']) if a['verdicts']['either rejected'] else 'none'}. {declines(a)}

On [Mathlib]({mathlib['job']}),
the kernel checked {a['mathlib']['checked']:,} declarations and admitted {word(a['mathlib']['axioms'])} axioms after
checking their types. It reported zero failures and zero budget declines.
""")
    return "".join(out)


def in_package(a):
    return f"""**Diesis {a['version']} placed {ordinal(a['place'])} of {a['checkers']}** in the
[{day(a['results'])} Lean Kernel Arena results]({a['run']}).
{'It accepted every valid proof and rejected every invalid one.' if not newer(a) else 'It gave no wrong verdict.' + newer(a)} These results
include startup on Lean {a['lean']} with {word(a['workers'])} workers. The Arena runs a native
build of the same source. These tools run on the .NET runtime, which needs more
time to start.

{workloads(a)}
"""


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


def arena_pages(root, a):
    """Each page with figures of the Arena, as it should be."""
    read = lambda name: (root / name).read_text(encoding="utf-8")
    picture = runpy.run_path(str(root / DRAW))
    readme = between("README.md", read("README.md"), BEGIN.format("the Arena"), END.format("the Arena"), in_readme(a))
    readme = once("README.md", readme, r"checks all of Mathlib in [\d.]+ seconds", f"checks all of Mathlib in {rough(a['workloads']['Mathlib']['wall'])} seconds")
    readme = once("README.md", readme, r"Seconds to check all of Mathlib\.[^\"]*", picture["times_said"]())
    yield "README.md", readme
    yield "docs/arena.md", between("docs/arena.md", read("docs/arena.md"), BEGIN.format("the Arena"), END.format("the Arena"), in_ranking(a))
    # nuget.org shows a comment as text, so here the sentences around the figures mark the place.
    yield "docs/nuget.md", between("docs/nuget.md", read("docs/nuget.md"), "## How fast is it?\n\n", "The [Arena](https://arena.lean-lang.org/) ranks checkers by correctness\n", in_package(a))


def version_pages(root, version):
    """Each page that tells people which version to take."""
    for name, pattern, least in (("README.md", r"(michaelreaton/Diesis@|> Please update to )v?[\w.+-]*\w", 2), ("docs/github-action.md", r"(michaelreaton/Diesis@|in place of `)v[\w.+-]*\w", 5),
                                 *((project, r"(<Version>)[^<]*", 1) for project in PROJECTS)):
        text, n = re.subn(pattern, lambda m: m.group(1) + ("v" if m.group(1)[-1] in "@`" else "") + version, (root / name).read_text(encoding="utf-8"))
        if n != least:
            raise Unfit(f"{name}: names the version {n} times, and not {least}")
        yield name, text


def write(root, pages):
    changed = []
    for name, text in list(pages):  # first all of them, so that a fault leaves each page as it was
        if (root / name).read_text(encoding="utf-8") != text:
            (root / name).write_text(text, encoding="utf-8", newline="\n")
            changed.append(name)
    return changed


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--results", type=Path, help="a results.json of the Arena")
    parser.add_argument("--version", help="the version that is about to come out")
    parser.add_argument("--offline", action="store_true", help="ask nobody")
    given, changed = parser.parse_args(), []
    figures_before = (ROOT / ARENA).read_bytes() if (ROOT / ARENA).exists() else None
    try:
        if given.version:
            changed += write(ROOT, version_pages(ROOT, held(VERSION, given.version)))
        before = json.loads((ROOT / ARENA).read_text(encoding="utf-8")) if (ROOT / ARENA).exists() else {}
        if not given.offline and not (given.version and not given.results):
            results = json.loads(given.results.read_bytes()) if given.results else json.load(urllib.request.urlopen(RESULTS, timeout=300))
            new = keep(results, before)
            # A new run in which nothing changed that we say is no reason to change a page.
            if {**new, "results": "", "run": ""} != {**before, "results": "", "run": ""}:
                (ROOT / ARENA).write_text(json.dumps(new, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
                changed.append(ARENA)
        changed += write(ROOT, arena_pages(ROOT, json.loads((ROOT / ARENA).read_text(encoding="utf-8"))))
    except (Unfit, KeyError, TypeError, OSError, ValueError) as fault:
        if figures_before is not None:
            (ROOT / ARENA).write_bytes(figures_before)
        print(f"Nothing more was written: {type(fault).__name__}: {fault}", file=sys.stderr)
        return 1
    runpy.run_path(str(ROOT / DRAW), run_name="__main__")
    print("Changed: " + ", ".join(dict.fromkeys(changed)) if changed else "Nothing to change.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
