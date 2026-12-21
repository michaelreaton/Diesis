#!/usr/bin/env python3
"""Replay trusted warm finalists as fresh Arena CLI processes without rebuilding."""

import argparse
import fcntl
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import statistics
import subprocess
import tempfile

status = runpy.run_path(str(Path(__file__).with_name("batch-status.py")))
meter = status["meter"]


def check(report, counts, workers):
    requested = re.findall(r"^  checking on ([0-9,]+) threads;", report, re.M)
    if (requested != ([] if workers == 1 else [f"{workers:,}"])
            or "Checking again on one thread." in report or "Checking on one thread:" in report):
        raise ValueError("Unexpected thread count or serial fallback")
    # Parallel scheduling may change the amount of fuel without changing a verdict.
    return meter["check_pass"](report, counts)


def schedule(ids, repeats):
    if repeats < 1 or len(ids) < 2 or len(set(ids)) != len(ids):
        raise ValueError("Select a reference and distinct finalists, with at least one pass")
    for i in range(repeats):
        for key in ids if i % 2 == 0 else reversed(ids):
            yield i, key


def compare(rows, ids):
    result = []
    for key in ids:
        group = [row for row in rows if row["id"] == key]
        counts = [r["cold_guest"] for r in group]
        median = statistics.median(counts)
        if key == ids[0]:
            cold_base, warm_base = median, group[0]["warm_guest"]
            ref_min, ref_max = min(counts), max(counts)
        warm_saving = 100 * (1 - group[0]["warm_guest"] / warm_base)
        cold_saving = 100 * (1 - median / cold_base)
        if key == ids[0]:
            evidence = "reference"
        elif len(counts) == 1:
            evidence = "single pass"
        elif min(counts) <= ref_max and max(counts) >= ref_min:
            evidence = "overlapping ranges"
        else:
            evidence = "separate ranges"
        result.append(dict(id=key, evidence=evidence, warm_saved_pct=warm_saving, cold_saved_pct=cold_saving,
                           cold_median=median, cold_min=min(counts), cold_max=max(counts),
                           reversal=cold_saving * warm_saving < 0))
    return result


def run(args):
    trials = list(schedule(args.ids, args.repeats))
    if any(k.upper().startswith(("DIESIS_", "COMPLUS_", "DOTNET_TC_", "DOTNET_TIERED"))
           for k in os.environ):
        raise ValueError("Unset checker and tiering overrides before measuring")
    if any(args.output.is_relative_to(p) for p in (args.session, args.batch, meter["trace"]["ROOT"])):
        raise ValueError("Use fresh output outside the batch, session and checkout")
    base = meter["batch"]["control"](args.session)
    snap = status["snapshot"](args.batch, args.ids[0], dict(base, path=str(args.session)))
    picks = {r["id"]: r for r in snap["rows"] if r["id"] in args.ids}
    if set(picks) != set(args.ids) or any(r["settings"] for r in picks.values()):
        raise ValueError(f"Require verified warm rows without overrides. Failures {snap['failed']}")
    prefix = []
    if not args.native_only:
        vg = shutil.which(args.valgrind)
        if not vg or subprocess.check_output([vg, "--version"], text=True).strip() != snap["version"]:
            raise ValueError("Use the warm measurement's Valgrind version")
        prefix = [os.path.abspath(vg), "--tool=cachegrind", "--smc-check=all",
                  "--aspace-minaddr=0x100000000", "--cachegrind-out-file=count"]
    args.output.mkdir(mode=0o700)
    rows = []
    plan = dict(input=base["input"], lean=base["lean"], counts=base["counts"], workers=args.workers,
                processors=8, warm_version=snap["version"], native_only=args.native_only, trials=trials,
                runners={k: {f: v[f] for f in ("runner", "source", "instructions", "fuel")}
                         for k, v in picks.items()},
                runtime=subprocess.check_output(["dotnet", "--list-runtimes"], text=True).splitlines())
    (args.output / "plan.json").write_text(json.dumps(plan, indent=2))
    for i, key in trials:
        trial = args.output / f"{i+1}-{key}"
        trial.mkdir()
        row = picks[key]
        with tempfile.TemporaryDirectory(dir=trial) as tmp:
            binary = Path(tmp)
            meter["restore"](args.batch / key, binary, row)
            # Meter.runtimeconfig.json is copied from the published CLI by measure-batch.
            shutil.copyfile(binary / "Meter.runtimeconfig.json", binary / "diesis.runtimeconfig.json")
            env = {k: v for k, v in os.environ.items() if not k.upper().startswith("DOTNET_")}
            env.update(DOTNET_PROCESSOR_COUNT="8", TMPDIR=tmp)
            if prefix:
                env["DOTNET_GCRegionRange"] = "0x400000000"
            cmd = [*prefix, "dotnet", binary / "diesis.dll", "--arena-export",
                   args.session / "sample.ndjson", "--jobs", str(args.workers)]
            with (trial / "stdout").open("x") as out, (trial / "stderr").open("x") as err:
                subprocess.run(cmd, cwd=trial, env=env, stdout=out, stderr=err, check=True)
            fuel = check((trial / "stdout").read_text(), base["counts"], args.workers)
            result = dict(id=key, iteration=i+1, source=row["source"], runner=row["runner"], fuel=fuel,
                          warm_guest=row["instructions"], warm_fuel=row["fuel"],
                          cold_guest=meter["count"](trial) if prefix else None)
            rows.append(result)
            with (args.output / "results.jsonl").open("a") as stream:
                print(json.dumps(result), file=stream)
            if prefix:
                print(f"{trial.name}  {result['cold_guest']:,} cold guest instructions", flush=True)
            else:
                print(f"{trial.name}  accepted  warm fuel {row['fuel']:,}  CLI fuel {fuel:,}", flush=True)
    if meter["batch"]["control"](args.session) != base:
        raise ValueError("Session changed during replay")
    if args.native_only:
        return
    summary = compare(rows, args.ids)
    (args.output / "comparison.json").write_text(json.dumps(summary, indent=2))
    print(f"Local guest savings against {args.ids[0]} on the same input. No Arena projection.")
    for r in summary:
        print(f"{r['id']}  warm {r['warm_saved_pct']:+.3f}%  cold {r['cold_saved_pct']:+.3f}%  "
              f"[{r['cold_min']:,}, {r['cold_max']:,}]  {r['evidence']}"
              + ("  median reversed" if r["reversal"] else ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("session", "batch", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--ids", nargs="+", required=True, help="reference first, then finalists")
    parser.add_argument("--workers", type=int, choices=(1, 8), default=8)
    parser.add_argument("--repeats", type=int, default=2, help="reverse order every other pass")
    parser.add_argument("--native-only", action="store_true", help="verify workers and verdicts without counting")
    parser.add_argument("--valgrind", default="valgrind")
    args = parser.parse_args()
    try:
        with (args.session / "lock").open() as lock:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
            run(args)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
