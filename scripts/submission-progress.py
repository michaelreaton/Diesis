"""Compare measured builds with Diesis 1.2.0 on the same input."""

import argparse
from collections import defaultdict
import csv
import math
from pathlib import Path
import re
from statistics import mean

DOCS = Path(__file__).resolve().parents[1] / "docs"
RELEASE = ("41071dcf59e0c18adb3100787b0e6b77a197bb4b", "nuget-1.2.0")
PREVIOUS = ("0d9cbb2ad5a0b0508a9885f9b600656afb8b7ec3", "nuget-1.1.0")
HISTORICAL = ("79909545d04f46b3d272158dc49e0e3017534d5c", "default")
NATIVE = ("cpu_s", "wall_s", "reader_s", "peak_kib")
COUNTERS = ("guest_instructions", "retired_instructions")


def comparisons(rows, baseline=RELEASE):
    """Require a fresh baseline and balanced runs within each measurement group."""
    groups = defaultdict(dict)
    identities = {}
    for row in rows:
        group = row["campaign"], row["input"], row["method"], int(row["jobs"])
        revision, kernel = row["revision"], row["kernel"]
        if (not re.fullmatch(r"[0-9a-f]{40}", revision) or not kernel or group[3] <= 0
                or not row["campaign"] or not row["input"] or not row["cpus"]):
            raise ValueError(f"Invalid build or job count in {group}")
        identity = row["sha256"], int(row["checked"]), int(row["assumed"])
        if (not re.fullmatch(r"[0-9a-f]{64}", identity[0]) or identity[1] <= 0 or identity[2] < 0
                or identities.setdefault(row["input"], identity) != identity):
            raise ValueError(f"Input hash or declaration counts changed in {group}")
        if row["verdict"] != "accepted" or int(row["failed"]) or int(row["budget"]):
            raise ValueError(f"Incomplete or unsuccessful check in {group}")
        method = row["method"]
        if method != "native" and method not in COUNTERS:
            raise ValueError(f"Unknown measurement method {method}")
        metrics = (*NATIVE, "fuel") if method == "native" else (method, "fuel")
        if any(row[key] for key in NATIVE + COUNTERS if key not in metrics):
            raise ValueError(f"Mixed measurement methods in {group}")
        values = {key: float(row[key]) if key.endswith("_s") else int(row[key]) for key in metrics}
        if any(not math.isfinite(x) or x <= 0 for x in values.values()):
            raise ValueError(f"Invalid measurement in {group}")
        runs = groups[group].setdefault((revision, kernel), {})
        if not row["run"] or row["run"] in runs:
            raise ValueError(f"Missing or duplicate run in {group}")
        runs[row["run"]] = values

    if not groups:
        raise ValueError("No measurements")
    revisions = {rev for builds in groups.values() for rev, _ in builds}
    width = 8 if len({rev[:8] for rev in revisions}) == len(revisions) else 40
    for group, builds in groups.items():
        base = builds.pop(baseline, None)
        if not base or not builds:
            raise ValueError(f"Need {baseline[0][:8]} {baseline[1]} and a comparison in {group}")
        for (revision, kernel), runs in builds.items():
            if runs.keys() != base.keys():
                raise ValueError(f"Unpaired runs for {revision} {kernel} in {group}")
            for key in next(iter(base.values())):
                start = mean(r[key] for r in base.values())
                end = mean(r[key] for r in runs.values())
                yield (*group, revision[:width], kernel, len(runs), key, start, end,
                       100 * (end / start - 1), start / end)


def summary(results):
    """One row per build and campaign, with a separate column for each measurement."""
    builds = defaultdict(dict)
    columns = {}
    for campaign, name, method, jobs, revision, kernel, _, metric, _, _, change, _ in results:
        if method == "native":
            if metric not in ("cpu_s", "wall_s", "peak_kib", "fuel"):
                continue
        elif metric != method:
            continue
        column = f"{name} {metric} ({jobs}w)"
        columns[column] = None
        builds[campaign, revision, kernel][column] = f"{change:+.2f}%"
    yield ("Campaign", "Revision", "Kernel", *columns)
    for build, values in builds.items():
        yield (*build, *(values.get(column, "—") for column in columns))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", nargs="?", type=Path)
    release = parser.add_mutually_exclusive_group()
    release.add_argument("--previous", action="store_true", help="Compare with Diesis 1.1.0")
    release.add_argument("--historical", action="store_true", help="Compare with the original Arena submission")
    parser.add_argument("--summary", action="store_true", help="Show cumulative changes by build")
    args = parser.parse_args()
    try:
        baseline, archive = RELEASE, "arena-progress.csv"
        if args.previous:
            baseline, archive = PREVIOUS, "release-progress.csv"
        elif args.historical:
            baseline, archive = HISTORICAL, "submission-progress.csv"
        data = args.csv or DOCS / archive
        with data.open(newline="") as stream:
            results = list(comparisons(csv.DictReader(stream), baseline))
    except (KeyError, OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(f"Change from {baseline[1]} ({baseline[0][:8]}) in each campaign (lower is better)")
    if args.summary:
        for row in summary(results):
            print(" | ".join(row))
        return
    print("Campaign  Input  Method  Jobs  Revision  Kernel  Runs  Metric  Baseline  Observed  Change  Baseline/observed")
    for *label, start, end, change, ratio in results:
        precision = 0 if label[-1] in COUNTERS and label[-2] == 1 else 3
        print(*label, f"{start:,.{precision}f}", f"{end:,.{precision}f}",
              f"{change:+.2f}%", f"{ratio:.3f}×", sep="  ")


if __name__ == "__main__":
    main()
