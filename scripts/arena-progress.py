"""Check a full Arena replay and measure the remaining Mathlib instruction budget."""

import argparse
from collections import Counter
import csv
from decimal import Decimal
import json
from pathlib import Path

# lean-jl on Lean 4.36.0, Arena f4fb1316. An absolute goal across rounds.
TARGET = 292_585_874_888
EVIDENCE = Path(__file__).resolve().parents[1] / "docs" / "arena-438"


def check_replay(tests, rows):
    pending = {test["name"]: test for test in tests}
    if len(pending) != len(tests) or "mathlib" not in pending:
        raise ValueError("Invalid Arena test manifest")
    totals = Counter()
    for row in rows:
        name = row["test"]
        test = pending.pop(name, None)
        if not test or row["sha256"] != test["sha256"] or row["expected"] != test["outcome"]:
            raise ValueError(f"Unknown, duplicate or mismatched test {name}")
        if row["exit"] not in {"accept": ("0",), "reject": ("1",), "either": ("0", "1")}[test["outcome"]]:
            raise ValueError(f"Unexpected exit {row['exit']} for {name}")
        totals[test["outcome"]] += 1
    if pending:
        raise ValueError(f"Missing {len(pending)} results including {next(iter(pending))}")
    return totals


def instructions(stream):
    records = [json.loads(line) for line in stream if line.strip()]
    event, = [r for r in records if r["event"] == "instructions"]
    value = Decimal(event["counter-value"])
    if (not value.is_finite() or value <= 0 or value != int(value)
            or event["pcnt-running"] != 100 or event["event-runtime"] <= 0):
        raise ValueError("Need a complete hardware instruction count")
    return int(value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path, help="Arena results.json for the replayed suite")
    parser.add_argument("--verdicts", type=Path, default=EVIDENCE / "verdicts.tsv")
    parser.add_argument("--perf", type=Path, default=EVIDENCE / "mathlib.perf.jsonl")
    args = parser.parse_args()
    try:
        tests = json.loads(args.results.read_text())["tests"]
        with args.verdicts.open(newline="") as stream:
            totals = check_replay(tests, csv.DictReader(stream, delimiter="\t"))
        with args.perf.open() as stream:
            count = instructions(stream)
    except (KeyError, OSError, TypeError, ValueError, ArithmeticError) as error:
        parser.error(str(error))
    print(f"{totals.total()} matched ({totals['accept']} accept, {totals['reject']} reject, "
          f"{totals['either']} either)")
    print(f"Mathlib {count:,} retired instructions. Historical target {TARGET:,}.")
    if count > TARGET:
        print(f"Remaining cut {count - TARGET:,} ({1 - TARGET / count:.2%}, {count / TARGET:.3f}x).")
    else:
        print(f"Target reached with {TARGET - count:,} instructions to spare.")


if __name__ == "__main__":
    main()
