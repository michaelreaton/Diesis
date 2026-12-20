#!/usr/bin/env python3
"""Quick native kernel comparison for an accepted Lean export. See docs/performance.md."""

import argparse
import concurrent.futures
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
KERNEL_FLAGS = {"v3": "-p:DiesisV3=true", "v4": "-p:DiesisV4=true", "v5": "-p:DiesisV5=true"}
DECL = re.compile(rb'^\{"(?:axiom|def|thm|opaque|inductive|quot)":')


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def fixed_inputs():
    # The loop replaces only the kernel assembly. Refuse to silently ignore
    # a changed driver, bench harness, SDK selection or project configuration.
    paths = [ROOT / name for name in ("Directory.Build.props", "global.json", ".editorconfig")]
    for folder in [ROOT / "bench/Diesis.Bench", *(ROOT / "src").glob("Diesis.*")]:
        paths.extend(folder.glob("*.csproj"))
        if folder.name != "Diesis.Core":
            paths.extend(folder.glob("*.cs"))
    return {str(p.relative_to(ROOT)): digest(p) for p in paths}


def lanes(shared_cpu=None):
    # Prefer siblings for quick screens. If other jobs contend for one
    # sibling, both arms can time-share a single logical CPU instead.
    allowed = os.sched_getaffinity(0)
    if shared_cpu is not None:
        if shared_cpu not in allowed:
            raise ValueError(f"CPU {shared_cpu} is outside the allowed CPU set")
        return shared_cpu, shared_cpu
    cpu = min(allowed)
    topology = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
    if topology.exists():
        for group in topology.read_text().strip().split(","):
            bounds = group.split("-")
            for other in range(int(bounds[0]), int(bounds[-1]) + 1):
                if other != cpu and other in allowed:
                    return cpu, other
    return cpu, cpu


def prefix(export, output, count):
    # lean4export 3.1 emits each declaration after all of its dependencies.
    with export.open("rb") as source, output.open("xb") as target:
        for line in source:
            target.write(line)
            if DECL.match(line):
                count -= 1
                if count == 0:
                    return
    raise ValueError("Too few declaration records in compact lean4export input")


def run_logged(args, log, env=None):
    with log.open("x") as out:
        result = subprocess.run(args, cwd=ROOT, env=env, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode:
        tail = "\n".join(log.read_text(errors="replace").splitlines()[-12:])
        raise ValueError(f"Exit {result.returncode}, see {log}\n{tail}")


def build(work, log, init, kernel):
    if kernel not in KERNEL_FLAGS:
        raise ValueError(f"Unknown kernel {kernel!r} in control manifest")
    project = "bench/Diesis.Bench" if init else "src/Diesis.Core"
    args = ["dotnet", "build", project, "-c", "Release", "-warnaserror",
            KERNEL_FLAGS[kernel], "--disable-build-servers", "--artifacts-path", work / "build"]
    if not init:
        args.extend(["--no-restore", "--no-incremental"])
    run_logged(args, log)
    runner = work / "build/bin/Diesis.Bench/release"
    if not init:
        shutil.copyfile(work / "build/bin/Diesis.Core/release/Diesis.Core.dll", runner / "Diesis.Core.dll")
    return runner


def report(text, repeats):
    def series(pattern):
        found = re.findall(pattern, text, re.MULTILINE)
        if len(found) != repeats + 1 or len(set(found)) != 1:
            raise ValueError(f"Missing or inconsistent {pattern} across checks")
        return int(found[0].replace(",", ""))

    counts = [series(rf"^{key} +([0-9,]+)") for key in ("Checked", "Assumed", "Failed", "Budget")]
    if counts[2:] != [0, 0] or len(re.findall("^VERDICT +accepted", text, re.M)) != repeats + 1:
        raise ValueError("Expected an accepted export on every pass")
    fuel = series(r"^  WORK: fuel burned ([0-9,]+),")
    samples = re.findall(r"^SCREEN ([0-9.]+) ([0-9.]+) ([0-9]+)$", text, re.M)
    if len(samples) != max(1, repeats):
        raise ValueError("Missing measured passes")
    return counts, fuel, [[float(x) for x in row] for row in samples]


def measure(folder, path, repeats, log, cpu):
    env = dict(os.environ, DOTNET_PROCESSOR_COUNT="1", DOTNET_TieredCompilation="0")
    run_logged(["taskset", "-c", str(cpu), "dotnet", folder / "Diesis.Bench.dll",
                "--screen", path, str(repeats)], log, env)
    return report(log.read_text(), repeats)


def compare(control, trial, *, warm):
    counts, fuel, left = control
    other, changed, right = trial
    if counts != other:
        raise ValueError(f"Verdict counts changed from {counts} to {other}")
    print(f"Accepted {counts[0]:,} checked, {counts[1]:,} assumed on every pass")
    label = "Warm medians" if warm else "Cold (incl. JIT)"
    print(f"{label:<18} {'Control':>16} {'Trial':>16} {'Delta':>10}")
    before = [*map(statistics.median, zip(*left)), fuel]
    after = [*map(statistics.median, zip(*right)), changed]
    for name, x, y in zip(("CPU ms", "Elapsed ms", "Allocated bytes", "Fuel"), before, after):
        delta = f"{100 * (y / x - 1):+.1f}%" if x else "n/a"
        print(f"{name:<18} {x:16,.1f} {y:16,.1f} {delta:>10}")
    for arm, rows in (("Control", left), ("Trial", right)):
        print(arm, "CPU ms", *(round(row[0], 1) for row in rows))
    if before[1] and after[1]:
        print(f"CPU / elapsed    Control {before[0]/before[1]:.1%}    Trial {after[0]/after[1]:.1%}")
    if (after[0] - before[0]) * (after[1] - before[1]) < 0:
        print("Timing inconclusive. CPU and elapsed time disagree on which build was faster.")
    print("Native screen only. Confirm promising changes with instruction counts and full checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="private scratch directory outside the repository")
    parser.add_argument("--init", type=Path, metavar="EXPORT", help="freeze current control in a new directory")
    parser.add_argument("--kernel", choices=KERNEL_FLAGS, help="select kernel at initialization (default v3)")
    parser.add_argument("--prefix", type=int, help="keep the first N declarations at initialization")
    parser.add_argument("--repeats", type=int, help="warm up and time N passes instead of one cold check")
    parser.add_argument("--cpu", type=int, help="time-share one logical CPU for both checks, keeping the build parallel")
    args = parser.parse_args()
    if args.kernel and not args.init:
        parser.error("--kernel only applies at initialization")
    if args.prefix is not None and (not args.init or args.prefix < 1):
        parser.error("--prefix requires --init and a positive count")
    if args.repeats is not None and args.repeats < 1:
        parser.error("--repeats must be positive")
    if args.init and args.cpu is not None:
        parser.error("--cpu only applies to comparisons")
    if any(k.startswith("DIESIS_") for k in os.environ):
        parser.error("Unset DIESIS_* overrides for a comparable run")
    work = args.work.resolve()
    if work.is_relative_to(ROOT):
        parser.error("Use a scratch directory outside the checkout")
    start = time.monotonic()
    manifest = work / "control.json"
    if args.init:
        work.mkdir(mode=0o700)
        path = args.init.resolve(strict=True)
        if args.prefix:
            prefix(path, work / "input.ndjson", args.prefix)
            path = work / "input.ndjson"
        kernel = args.kernel or "v3"
        baseline = build(work, work / "init.log", True, kernel)
        shutil.copytree(baseline, work / "control")
        manifest.write_text(json.dumps(dict(root=str(ROOT), path=str(path), sha256=digest(path),
                                            fixed=fixed_inputs(), kernel=kernel)))
        print(f"Control ready in {time.monotonic()-start:.2f}s at {work}")
        return

    cpus = lanes(args.cpu)
    with manifest.open() as file:
        fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
        info = json.load(file)
        path = Path(info["path"])
        if info["root"] != str(ROOT) or digest(path) != info["sha256"] or info["fixed"] != fixed_inputs():
            parser.error("Checkout or input changed. Initialize a fresh control.")
        run = Path(tempfile.mkdtemp(prefix="run-", dir=work))
        print("Logs", run, flush=True)
        trial = build(work, run / "build.log", False, info.get("kernel", "v3"))
        print(f"Build and input verification {time.monotonic()-start:.2f}s", flush=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as executor:
            jobs = []
            for cpu, (arm, folder) in zip(cpus, (("control", work / "control"), ("trial", trial))):
                print(arm, "CPU", cpu, "Core SHA256", digest(folder / "Diesis.Core.dll"))
                jobs.append(executor.submit(measure, folder, path, args.repeats or 0, run / (arm + ".log"), cpu))
            compare(*(job.result() for job in jobs), warm=args.repeats is not None)
        print(f"Total {time.monotonic()-start:.2f}s")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
