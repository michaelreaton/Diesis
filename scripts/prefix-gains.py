#!/usr/bin/env python3
"""Separate the savings on a short input from the change as that input grows."""

import argparse
import json
from pathlib import Path
import re
import runpy
import sys

status = runpy.run_path(str(Path(__file__).with_name("batch-status.py")))


def sessions(short, long):
    pair = [dict(status["meter"]["batch"]["control"](p), path=str(p)) for p in (short, long)]
    if any(pair[0][k] != pair[1][k] for k in ("lean", "source", "instrument", "settings")):
        raise ValueError("Different controls")
    with (short / "sample.ndjson").open("rb") as a, (long / "sample.ndjson").open("rb") as b:
        while chunk := a.read(1024 * 1024):
            if b.read(len(chunk)) != chunk:
                raise ValueError("Inputs are not nested prefixes")
        if not b.read(1):
            raise ValueError("Identical inputs")
    return pair


def breakdown(path, total):
    """Account for every Ir in the plain Cachegrind output used by the meter."""
    counts = dict(copy_fill=0, other_named=0, unnamed=0)
    bucket = None
    with path.open() as stream:
        for line in stream:
            if line.startswith("fn="):
                name = line[3:].strip()
                if name == "???":
                    bucket = "unnamed"
                elif re.match(r"^_*(?:memcpy|memmove|memset|mempcpy|bzero)(?:[_@]|$)", name):
                    bucket = "copy_fill"
                else:
                    bucket = "other_named"
            elif line.startswith("fl="):
                bucket = None
            elif line.startswith(("cmd:", "summary:", "desc:", "events:")):
                if line.startswith("events:") and line.split() != ["events:", "Ir"]:
                    raise ValueError(f"Unexpected events in {path}")
            elif line.strip():
                fields = line.split()
                if bucket is None or len(fields) != 2 or not all(v.isdecimal() for v in fields):
                    raise ValueError(f"Unrecognized cost record in {path}")
                counts[bucket] += int(fields[1])
    if sum(counts.values()) != total:
        raise ValueError(f"Costs do not add up in {path}")
    return counts


def load(session, folder, slot):
    report = status["snapshot"](Path(folder), slot, session)
    if not report["ready"]:
        raise ValueError(f"{folder}/{slot} {report['failed'].get(slot, 'unavailable')}")
    row = next(row for row in report["rows"] if row["id"] == slot)
    costs = breakdown(Path(folder) / slot / "count", row["instructions"])
    return dict(row, version=report["version"], path=str(folder), input=report["input"], costs=costs)


def ledger(pairs):
    rows = []
    names = set()
    for name, small, large in pairs:
        if name in names:
            raise ValueError(f"Repeated step {name}")
        names.add(name)
        if any(small[k] != large[k] for k in ("source", "runner", "settings", "probe", "version")):
            raise ValueError(f"{name} needs the same measured runner and settings on both inputs")
        if rows and any(small[k] != rows[0]["short"][k] for k in ("version", "probe")):
            raise ValueError("Different meters")
        step = dict(name=name, short=small, long=large)
        if rows:
            for key, trial in (("short", small), ("long", large)):
                previous = rows[-1][key]
                prev = previous["instructions"]
                first = rows[0][key]["instructions"]
                trial.update(increment=prev - trial["instructions"], net=first - trial["instructions"])
                trial["by_cost"] = {k: previous["costs"][k] - n for k, n in trial["costs"].items()}
            a, b = small["increment"], large["increment"]
            step.update(growth=b - a, reversal=a * b < 0)
        rows.append(step)
    return rows


def display(rows):
    print("Warm guest instructions saved at each step. Negative means more work.")
    for row in rows:
        print(row["name"], row["short"]["source"][:12])
        for key in ("short", "long"):
            trial = row[key]
            line = f"  {key:5} {trial['instructions']:>15,}"
            if "increment" in trial:
                line += f"  step {trial['increment']:+,}  net {trial['net']:+,}"
            if p := trial["projection"]:
                line += f"  {p['saved_vs_110_pct']:.3f}% vs 1.1.0  {p['cut_to_first_pct']:.3f}% to first"
            print(line, "[cached]" if trial["reused"] else "")
            if "by_cost" in trial:
                costs = trial["by_cost"]
                print(f"        copy/fill {costs['copy_fill']:+,}  other named {costs['other_named']:+,}"
                      f"  unnamed {costs['unnamed']:+,}")
        if "growth" in row:
            print(f"  Change in step savings {row['growth']:+,}", "SIGN REVERSAL" if row["reversal"] else "")
    print("Growth includes different runtime and cache costs. It is not a direct count of later declarations.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("short", type=Path)
    parser.add_argument("long", type=Path)
    parser.add_argument("--step", nargs=4, metavar=("NAME", "SLOT", "SHORT_BATCH", "LONG_BATCH"),
                        action="append", required=True, help="start with the baseline, then each combination in order")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    a, b = sessions(args.short.resolve(), args.long.resolve())
    rows = ledger((name, load(a, x, slot), load(b, y, slot)) for name, slot, x, y in args.step)
    if args.json:
        print(json.dumps(rows, indent=2))
    else:
        display(rows)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(f"Cannot compare prefixes. {exc}")
