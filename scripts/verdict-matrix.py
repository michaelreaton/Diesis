#!/usr/bin/env python3
"""Replay pinned positive and negative exports on trusted measured CLI builds without compiling."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

status = runpy.run_path(str(Path(__file__).with_name("batch-status.py")))
meter = status["meter"]


def cases(manifest, only, audit=False):
    names = set()
    selected = []
    with manifest.open(newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            name = row["test"]
            if not name or name in names or row["expected"] not in ("accept", "reject", "either"):
                raise ValueError(f"Duplicate or invalid case {name}")
            names.add(name)
            if not only or name in only:
                if not row["path"] or not re.fullmatch("[a-f0-9]{64}", row["sha256"] or ""):
                    raise ValueError(f"Missing path or invalid digest for {name}")
                case = dict(test=name, expected=row["expected"], sha256=row["sha256"],
                            path=str((manifest.parent / row["path"]).resolve()))
                if audit:
                    case.update(exit=int(row["exit"]), log=str((manifest.parent / row["log"]).resolve()))
                selected.append(case)
    if not selected or set(only) - names:
        raise ValueError(f"Empty or unknown selection {sorted(set(only) - names)}")
    return selected


def evidence(code, report):
    """A parser rejection differs from a failed judgment, even when both exit 1."""
    verdicts = re.findall(r"^VERDICT +([^: \n]+):", report, re.M)
    if len(verdicts) != len(re.findall(r"^VERDICT\b", report, re.M)):
        raise ValueError("unrecognized verdict line")
    invalid = re.findall(r"^REJECTED +the export is not well formed:", report, re.M)
    if code == 2 and "BadHeader" in report and not verdicts:
        raise ValueError("header declined, check the Lean profile")
    if code == 1 and len(invalid) == 1 and not verdicts:
        return dict(verdict="malformed")
    if invalid or code not in (0, 1) or verdicts != [("accepted", "rejected")[code]]:
        raise ValueError(f"exit {code} with verdicts {verdicts} and {len(invalid)} parser rejections")
    counts = {}
    for field in ("Checked", "Assumed", "Failed", "Budget"):
        nums = re.findall(rf"^{field} +([0-9,]+)\b", report, re.M)
        if len(nums) != 1:
            raise ValueError(f"missing or duplicate {field}")
        counts[field] = int(nums[0].replace(",", ""))
    if counts["Budget"] or bool(counts["Failed"]) != bool(code):
        raise ValueError(f"exit {code} disagrees with counts {counts}")
    return dict(verdict=verdicts[0], counts=counts)


def diagnose(expected, result, reference):
    if "error" in result:
        return "invalid run"
    if expected != "either" and (result["verdict"] == "accepted") != (expected == "accept"):
        return "wrong verdict"
    if "error" in reference:
        return "missing reference"
    if result["verdict"] != reference["verdict"]:
        return "verdict changed"
    if result.get("counts") != reference.get("counts"):
        return "counts changed"
    return "match"


def score(name, code, log, expected, prior):
    try:
        result = evidence(code, log.read_text(errors="replace"))
    except (ValueError, OSError) as error:
        result = dict(error=str(error))
    reason = diagnose(expected, result, prior[0] if prior else result)
    return dict(build=name, exit=code, reason=reason, log=str(log), **result)


def replay(item, output, binaries, env, workers):
    index, case = item
    folder = output / f"{index:04d}"
    folder.mkdir()
    # Keep the same bytes for every cell, even when the original export is regenerated.
    rows = []
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        sample = Path(tmp) / "case.ndjson"
        shutil.copyfile(case["path"], sample)
        with sample.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != case["sha256"]:
                raise ValueError(f"Input changed for {case['test']}")
        sample.chmod(0o400)
        for name, program in binaries.items():
            log = folder / f"{name}.log"
            with log.open("xb") as stream:
                run = subprocess.run(["dotnet", program, "--arena-export", sample, "--jobs", str(workers)],
                                     cwd=folder, env=dict(env, TMPDIR=tmp), stdout=stream, stderr=subprocess.STDOUT)
            rows.append(score(name, run.returncode, log, case["expected"], rows))
    return dict(**case, results=rows)


def run(args):
    if args.jobs < 1 or args.workers < 1:
        raise ValueError("Use positive concurrency and worker counts")
    if any(k.upper().startswith(("DIESIS_", "COMPLUS_", "DOTNET_TC_", "DOTNET_TIERED")) for k in os.environ):
        raise ValueError("Unset checker and runtime overrides")
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith("DOTNET_")}
    env["DOTNET_PROCESSOR_COUNT"] = str(args.workers)
    base = meter["batch"]["control"](args.session)
    selected = cases(args.manifest, args.only)
    picks = {}
    for name, batch, key in args.build:
        if not re.fullmatch(r"[a-zA-Z0-9_-]+", name) or name in picks:
            raise ValueError(f"Invalid or repeated build name {name}")
        batch = Path(batch).resolve()
        snap = status["snapshot"](batch, key, dict(base, path=str(args.session)))
        if not snap["ready"]:
            raise ValueError(f"Unverified build {name} at {batch}/{key} {snap['failed']}")
        row = next(r for r in snap["rows"] if r["id"] == key)
        if row["settings"]:
            raise ValueError(f"Build {name} needs runtime overrides")
        picks[name] = dict(row, batch=str(batch))
    if any(args.output.is_relative_to(p) for p in [args.session, meter["trace"]["ROOT"],
                                                  *(Path(r["batch"]) for r in picks.values())]):
        raise ValueError("Use fresh output outside the checkout, session and measured batches")
    args.output.mkdir(mode=0o700)
    plan = dict(builds=picks, cases=selected, workers=args.workers, jobs=args.jobs, lean=base["lean"])
    (args.output / "plan.json").write_text(json.dumps(plan, indent=2))
    with tempfile.TemporaryDirectory(dir=args.output) as tmp:
        binaries = {}
        for name, row in picks.items():
            folder = Path(tmp) / name
            folder.mkdir()
            meter["restore"](Path(row["batch"]) / row["id"], folder, row)
            shutil.copyfile(folder / "Meter.runtimeconfig.json", folder / "diesis.runtimeconfig.json")
            binaries[name] = folder / "diesis.dll"
        with ThreadPoolExecutor(args.jobs) as pool:
            def check(item):
                return replay(item, args.output, binaries, env, args.workers)
            return record(args.output, len(picks), pool.map(check, enumerate(selected, 1)))


def audit(args):
    """Read archived logs only. A fresh replay checks the referenced export bytes."""
    selected = cases(args.manifest, args.only, audit=True)
    if args.output.is_relative_to(meter["trace"]["ROOT"]):
        raise ValueError("Use fresh output outside the checkout")
    args.output.mkdir(mode=0o700)
    (args.output / "plan.json").write_text(json.dumps(dict(audit=True, cases=selected), indent=2))

    def inspect(case):
        result = score("archive", case["exit"], Path(case["log"]), case["expected"], [])
        return dict(**case, results=[result])

    return record(args.output, 1, map(inspect, selected))


def record(output, builds, rows):
    failed = []
    count = 0
    with (output / "results.jsonl").open("x") as stream:
        for count, case in enumerate(rows, 1):
            print(json.dumps(case), file=stream, flush=True)
            problems = [r for r in case["results"] if r["reason"] != "match"]
            if problems:
                failed.append(case)
                print(case["test"], *[f"{r['build']} {r['reason']} {r.get('error', '')}" for r in problems],
                      flush=True)
    if not count:
        raise ValueError("No case results")
    if failed:
        with (output / "failures.tsv").open("x", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=("test", "expected", "sha256", "path"),
                                    delimiter="\t", extrasaction="ignore")
            writer.writeheader()
            writer.writerows(failed)
    print(f"{count} cases × {builds} builds · {len(failed)} for review")
    return bool(failed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    offline = commands.add_parser("audit", help="check archived logs without executing any build")
    fresh = commands.add_parser("replay", help="run archived builds directly on pinned cases")
    fresh.add_argument("session", type=lambda s: Path(s).resolve())
    for command in (offline, fresh):
        for arg in ("manifest", "output"):
            command.add_argument(arg, type=lambda s: Path(s).resolve())
        command.add_argument("--only", nargs="+", default=[], help="exact case names for a focused replay")
    fresh.add_argument("--build", action="append", nargs=3, required=True, metavar=("NAME", "BATCH", "SLOT"),
                        help="first build supplies reference verdicts and counts")
    fresh.add_argument("--jobs", type=int, default=1, help="parallel exports")
    fresh.add_argument("--workers", type=int, default=8, help="checker workers per process")
    args = parser.parse_args()
    try:
        if args.command == "audit":
            raise SystemExit(int(audit(args)))
        with (args.session / "lock").open() as lock:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
            raise SystemExit(int(run(args)))
    except (ValueError, KeyError, TypeError, OSError, csv.Error) as error:
        parser.error(str(error))
