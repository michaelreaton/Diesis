#!/usr/bin/env python3
"""Report only a fresh trial's incremental saving against the round goal."""

import argparse
import fcntl
import math
from pathlib import Path
import runpy
import sys

campaign = runpy.run_path(str(Path(__file__).with_name("campaign.py")))
meter = campaign["meter"]


def progress(rows, previous, trial, goal):
    if not math.isfinite(goal) or not 0 < goal <= 100:
        raise ValueError("Supply the positive percentage reduction targeted this round")
    refs = [r for r in rows.values() if r["source"] == previous and not r["settings"]]
    if len(refs) != 1:
        raise ValueError("Expected exactly one unmodified previous-round runner")
    ref = refs[0]
    row = rows.get(trial)
    if not row or trial == "control" or row is ref:
        raise ValueError("Select a measured candidate")
    if any("reused" in r for r in (ref, row)):
        raise ValueError("Replay the candidate and previous round together before reporting")
    gain = 100 * (ref["instructions"] - row["instructions"]) / ref["instructions"]
    return f"{gain:+.4f}% vs previous round · {100 * gain / goal:.2f}% of the {goal:g}% goal"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("session", type=Path)
    parser.add_argument("measurement", type=Path)
    parser.add_argument("trial")
    parser.add_argument("--previous", required=True, help="full source fingerprint of the previous round")
    parser.add_argument("--goal", required=True, type=float, help="round instruction reduction target in percent")
    args = parser.parse_args()
    session = args.session.resolve()
    with (session / "lock").open() as lock:
        fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        base = meter["batch"]["control"](session)
    report, rows = campaign["checked"](args.measurement)
    meter["reuse_index"](report, base, report["version"])
    for key, row in rows.items():
        expected = dict(counts=base["counts"], fuel=row["fuel"])
        meter["check_report"]((args.measurement / key / "stdout").read_text(), expected)
    print(progress(rows, args.previous, args.trial, args.goal))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError) as exc:
        sys.exit(f"Cannot report this trial. {exc}")
