#!/usr/bin/env python3
"""Inspect live measure-batch directories without waiting for the slowest trial."""

import argparse
import json
from pathlib import Path
import re
import runpy
import sys

meter = runpy.run_path(str(Path(__file__).with_name("measure-batch.py")))


def completed(path):
    # A worker appends one flushed line after it closes its evidence files.
    # A concurrent read can catch the final line before its newline.
    if not path.exists():
        return
    with path.open("rb") as stream:
        for line in stream:
            if line.endswith(b"\n"):
                yield json.loads(line)


def stage(folder):
    if (folder / "stdout").exists():
        with (folder / "stdout").open("rb") as stream:
            return "second pass" if b"\nMEASURE\n" in stream.read() else "first pass"
    if (folder / "preflight.stdout").exists():
        return "preflight"
    return "preparing" if folder.exists() else "no output"


def verify(folder, row, plan):
    if type(row["fuel"]) is not int or type(row["instructions"]) is not int:
        raise ValueError("missing numeric fuel or instructions")
    if meter["runner_hash"](folder) != row["runner"] or meter["probe_hash"](folder) != row["probe"]:
        raise ValueError("runner or probe changed")
    if meter["count"](folder) != row["instructions"]:
        raise ValueError("raw count changed")
    if row["id"] == "control" and (row["source"] != plan["source"] or row["fuel"] != plan["fuel"]):
        raise ValueError("control mismatch")
    if row.get("preflight_fuel", row["fuel"]) != row["fuel"]:
        raise ValueError("preflight mismatch")
    meter["check_report"]((folder / "stdout").read_text(), dict(counts=plan["counts"], fuel=row["fuel"]))


def snapshot(root, reference, session=None):
    schedule = root / "schedule.json"
    if schedule.exists():
        plan = json.loads(schedule.read_text())
        if plan["check_only"]:
            raise ValueError("native checks have no instruction counts")
        if session and plan["input"] != session["input"]:
            raise ValueError("different session input")
        if session and "path" in session:
            if any(plan[k] != session[k] for k in ("lean", "counts", "source", "fuel")):
                raise ValueError("different session control")
            plan["path"] = session["path"]
    elif session:
        # Older runs have no schedule. Verify their recorded Cachegrind command
        # against the supplied session and show only slots already on disk.
        trials = [dict(id=p.name, label="") for p in sorted(root.iterdir())
                  if p.is_dir() and (p.name == "control" or p.name.isdecimal())]
        plan = dict(session, trials=trials, version=None)
    else:
        raise ValueError("no schedule yet, supply --session for older measurements")
    slots = {r["id"]: r["label"] for r in plan["trials"]}
    if len(slots) != len(plan["trials"]) or any(k != "control" and not k.isdecimal() for k in slots):
        raise ValueError("invalid schedule")
    waiting = slots.copy()
    failed, valid = {}, {}
    for row in completed(root / "results.jsonl"):
        key = row["id"]
        if key not in waiting:
            raise ValueError(f"unexpected or repeated trial {key}")
        del waiting[key]
        if "error" in row:
            failed[key] = row.get("first_failure") or row["error"]
            continue
        folder = root / key
        try:
            if "path" in plan:
                raw = (folder / "stderr").read_text()
                if not any(line.endswith(f" Command: dotnet Meter.dll {plan['path']}/sample.ndjson")
                           for line in raw.splitlines()):
                    raise ValueError("different input path")
                version = re.search(r"Using Valgrind-([\d.]+) and LibVEX", raw)
                if not version or plan["version"] not in (None, "valgrind-" + version[1]):
                    raise ValueError("unknown or mixed Valgrind version")
                plan["version"] = "valgrind-" + version[1]
            verify(folder, row, plan)
        except (ValueError, OSError, KeyError) as exc:
            failed[key] = str(exc)
            continue
        valid[key] = row
    ref = valid.get(reference)
    ranked = []
    for key, row in valid.items():
        item = dict(id=key, label=row["label"], instructions=row["instructions"], fuel=row["fuel"],
                    runner=row["runner"], probe=row["probe"],
                    reused="reused" in row, source=row["source"], settings=row.get("settings", {}))
        if ref:
            saved = ref["instructions"] - row["instructions"]
            fuel = ref["fuel"] - row["fuel"]
            item.update(saved=saved, saved_pct=100 * saved / ref["instructions"], fuel_saved=fuel,
                        opposite_sign=saved * fuel < 0,
                        projection=meter["standings"](plan, plan["version"], row["instructions"]))
        ranked.append(item)
    ranked.sort(key=lambda item: (item["instructions"], item["id"]))
    pending = {k: dict(stage=stage(root / k), label=v) for k, v in waiting.items()}
    return dict(path=str(root), input=plan["input"], counts=plan["counts"], version=plan["version"],
                reference=reference, ready=bool(ref),
                pending=pending, failed=failed, rows=ranked)


def display(report):
    ref = report["reference"]
    print(f"{report['path']} · {report['counts'][0]:,} checked per pass · provisional · reference {ref}")
    if not report["ready"]:
        print("Reference unavailable. No relative scores.")
    for r in report["rows"]:
        line = f"{r['id']:>7} {r['source'][:10]} {r['instructions']:15,}"
        if report["ready"]:
            line += f"  {r['saved_pct']:+8.4f}% saved  {r['fuel_saved']:+10,} fuel saved"
            if p := r["projection"]:
                line += f"  {p['saved_vs_110_pct']:+.3f}% vs 1.1.0  {p['cut_to_first_pct']:.3f}% to first"
            if r["opposite_sign"]:
                line += "  [fuel and instructions disagree]"
        print(line, "[cached]" if r["reused"] else "", r["label"])
    for key, reason in report["failed"].items():
        print(f"{key:>7} failed  {reason}")
    for key, item in report["pending"].items():
        print(f"{key:>7} {item['stage']}  {item['label']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folders", nargs="+", type=Path)
    parser.add_argument("--ref", required=True, help="reference slot in each batch, e.g. 001")
    parser.add_argument("--session", type=Path, help="frozen session for batches made before schedule.json")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    session = None
    if args.session:
        session = meter["batch"]["control"](args.session)
        session["path"] = str(args.session.resolve())
    reports = [snapshot(folder, args.ref, session) for folder in args.folders]
    if args.json:
        print(json.dumps(reports, indent=2))
    else:
        for report in reports:
            display(report)
    return int(any(r["failed"] for r in reports))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, KeyError) as exc:
        sys.exit(f"Cannot inspect measurements. {exc}")
