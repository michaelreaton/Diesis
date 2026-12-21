#!/usr/bin/env python3
"""Count warm guest instructions on uninstrumented V5 builds of a traced or prepared batch."""

import argparse
import concurrent.futures as futures
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import traceback

batch = runpy.run_path(str(Path(__file__).with_name("trace-batch.py")))
trace = batch["trace"]


# Warm samples for 1.1.0 and 1.2.0 on the same Lean 4.38.0-rc1 inputs.
# See docs/kernel-tracing.md for the matched full-process measurements.
RELEASE_SAMPLES = {
    "3ecc466b27e2b18099b0aa843a0f99409475f4a71c8d1bf184c413adfd4e67a2": (9_204_421_800, 5_017_538_283),
    "133fc2c8aaf7f201b59a81a637eb634a6b897b5888011ea0de7dcf9fff83842f": (48_557_201_527, 27_115_936_629),
}
MATHLIB_110 = 509_053_013_031
MATHLIB_120 = 324_008_579_481
# Zero wrong verdicts and an accepted Mathlib. Exclude Diesis and the
# official reference. Keep a returning checker's current result even
# when the archived one was faster. See docs/kernel-tracing.md.
CURRENT = {
    "lean-jl": 249_792_264_360,
    "nano-lean": 330_592_887_715,
    "slean": 404_531_364_744,
    "gruszka": 461_989_712_588,
    "kefir": 968_437_372_823,
    "kefir-wasm": 1_422_307_314_378,
    "pestka": 1_478_184_534_097,
    "con-ron": 3_495_165_190_813,
    "lean-ember": 3_908_887_019_635,
    "con-agua": 4_031_508_268_167,
    "con-leche": 6_205_241_635_510,
}
RETURNING = {
    "hyperlean": 266_783_012_568,
    "sieve": 305_914_690_222,
    "leck-kernel": 307_906_046_440,
    "alien": 312_934_888_564,
    "leap-kernel": 488_354_084_228,
    "mathgraph": 522_521_364_780,
    "mathpaperlean": 773_091_386_723,
    "con-ron-stream": 3_485_242_389_425,
    "nanobruijn": 4_642_997_625_689,
    "nanoda": 5_891_128_584_385,
    "pestka-wasm": 6_284_559_680_590,
    "tenet-jvm": 7_568_612_239_892,
    "official-nightly": 9_807_150_313_758,
    "eink0rn": 10_230_947_749_477,
    "ind-models": 12_935_119_589_335,
    "kiota": 13_432_216_660_523,
    "tenet": 17_191_956_125_053,
    "tenet-hs": 18_443_578_410_441,
}
COMBINED = CURRENT | RETURNING
FIRST_MATHLIB = min(COMBINED.values())
# Changes from the frozen December 20 field to Arena revision ebd2ad5e.
DEC21 = CURRENT | {
    "lean-jl": 250_031_607_785,
    "hyperlean": 262_014_305_227,
    "slean": 325_849_735_527,
    "nano-lean": 332_509_983_593,
    "rpylean": 371_016_459_628,
    "sokonanoda": 449_340_404_007,
}


def standings(base, version, count):
    """Estimate from the change between two measured releases on this exact input."""
    samples = RELEASE_SAMPLES.get(base["input"])
    if not samples or base["lean"] != "4.38.0-rc1" or version != "valgrind-3.26.0":
        return None
    if type(count) is not int or count <= 0:
        raise ValueError("Expected a positive instruction count")
    old, new = samples
    # Fit a line through both releases instead of assuming the warm prefix
    # and the full process save the same percentage. Keep rank math exact.
    span = old - new
    change = MATHLIB_110 - MATHLIB_120
    numerator = MATHLIB_120 * span + (count - new) * change
    estimate = numerator / span

    def beat(score):
        # Ties still have to be beaten.
        return new + ((score - MATHLIB_120) * span - 1) // change

    ahead = {name: score for name, score in COMBINED.items() if numerator >= score * span}
    nearest = max(ahead, key=ahead.get, default=None)
    return dict(release_sample=new, release_mathlib=MATHLIB_120, first_mathlib=FIRST_MATHLIB,
                sample_110=old, mathlib_110=MATHLIB_110, sample_120=new, mathlib_120=MATHLIB_120,
                extrapolated=not new <= count <= old,
                rank_dec21=1 + sum(numerator >= score * span for score in DEC21.values()),
                rank_current=1 + len(ahead.keys() & CURRENT.keys()), rank_combined=1 + len(ahead),
                next_combined=nearest, next_max_sample=beat(ahead[nearest]) if nearest else None,
                first_max_sample=beat(FIRST_MATHLIB),
                saved_vs_120_pct=100 * (1 - count / new),
                estimated_saved_vs_120_pct=100 * (1 - estimate / MATHLIB_120),
                saved_vs_110_pct=100 * (1 - count / old), estimated_mathlib=round(estimate),
                estimated_saved_vs_110_pct=100 * (1 - estimate / MATHLIB_110),
                cut_to_first_pct=100 * max(0, 1 - FIRST_MATHLIB / estimate))


def comparison(p):
    if not p or "saved_vs_120_pct" not in p:
        return "1.2.0 and first unavailable for this sample"
    kind = "extrapolated" if p["extrapolated"] else "estimated"
    return (f'{p["saved_vs_120_pct"]:+.3f}% on prefix vs 1.2.0 · '
            f'{p["estimated_mathlib"]/1e9:.2f}B {kind} · '
            f'{p["estimated_saved_vs_120_pct"]:+.3f}% vs 1.2.0 on Mathlib · '
            f'{p["cut_to_first_pct"]:.3f}% to hypothetical first · '
            f'#{p["rank_dec21"]} Dec 21 / #{p["rank_combined"]} combined Dec 20')


def runner_files(folder):
    return sorted(dll.name for dll in folder.glob("*.dll")) + ["Meter.deps.json", "Meter.runtimeconfig.json"]


def runner_hash(folder):
    digest = hashlib.sha256()
    for name in runner_files(folder):
        digest.update(name.encode() + b"\0")
        digest.update(hashlib.sha256((folder / name).read_bytes()).digest())
    return digest.hexdigest()


def check_report(text, expected):
    passes = text.split("\nMEASURE\n")
    if len(passes) != 2:
        raise ValueError("Expected a warmup and a measured check")
    fuel = expected.get("fuel")
    for report in passes:
        fuel = check_pass(report, expected["counts"], fuel)
    return fuel


def check_pass(report, counts, fuel=None):
    if re.findall(r"^VERDICT +(\S+)", report, re.M) != ["accepted:"]:
        raise ValueError("Expected one accepted verdict per pass")
    for key, value in zip(("Checked", "Assumed", "Failed", "Budget", "  WORK: fuel burned"),
                          [*counts, fuel], strict=True):
        numbers = re.findall("^" + key + r" +([0-9,]+)", report, re.M)
        if len(numbers) != 1:
            raise ValueError(f"Expected one {key} count")
        n = int(numbers[0].replace(",", ""))
        if key == "  WORK: fuel burned" and value is None:
            fuel = n
        elif n != value:
            raise ValueError(f"Different {key} from reference check")
    return fuel


def count(folder):
    with (folder / "count").open() as f:
        totals = [line.split() for line in f if line.startswith("summary:")]
    refs = re.findall(r"I +refs: +([0-9,]+)", (folder / "stderr").read_text(), re.M)
    if len(totals) != 1 or len(totals[0]) != 2 or len(refs) != 1:
        raise ValueError("Expected one Cachegrind instruction total")
    n = int(totals[0][1])
    if n <= 0 or n != int(refs[0].replace(",", "")):
        raise ValueError("Inconsistent Cachegrind instruction count")
    return n


def build(staged, lean, log):
    subprocess.run(["dotnet", "publish", "src/Diesis.Cli", "-c", "Release", "-p:DiesisV5=true",
                    f"-p:LeanVersion={lean}", "--disable-build-servers", "-o", "out"],
                   cwd=staged, stdout=log, stderr=subprocess.STDOUT, check=True)
    return staged / "out"


def harness(work, include, log):
    # The checker projects and their runtime options are unchanged.
    project = work / "driver"
    project.mkdir()
    shutil.copyfile(work / "control/global.json", project / "global.json")
    shutil.copyfile(Path(__file__).with_name("Measure.cs"), project / "Measure.cs")
    (project / "Meter.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net11.0</TargetFramework></PropertyGroup>
  <ItemGroup><Reference Include="../control/out/*.dll" /></ItemGroup>
</Project>""")
    subprocess.run(["dotnet", "build", "-c", "Release", "--disable-build-servers", "-o", "out"],
                   cwd=project, stdout=log, stderr=subprocess.STDOUT, check=True)
    out = project / "out"
    subprocess.run(["cc", "-I", include, "-shared", "-fPIC", "-x", "c", "-", "-o", out / "libmeterprobe.so"],
                   input=b"""#include <valgrind/cachegrind.h>
void start_measure(void) { CACHEGRIND_START_INSTRUMENTATION; }
void stop_measure(void) { CACHEGRIND_STOP_INSTRUMENTATION; }
""", stdout=log, stderr=subprocess.STDOUT, check=True)
    return out


def trial_input(trial, prepared):
    data = json.loads((trial / ("source.json" if prepared else "trace.json")).read_text())
    if prepared:
        if "fuel" in data or (not data["settings"] and "patch" not in data):
            raise ValueError("Invalid prepared source")
    else:
        trace["validate"](data)
        if type(data.get("fuel")) is not int:
            raise ValueError("Missing traced fuel")
    return data


def stage_trial(trial, expected, source, work, log):
    raw = (trial / "idea.diff").read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected["patch"]:
        raise ValueError("Patch digest changed")
    members = json.loads((trial / "members.json").read_text())
    paths = []
    offset = 0
    for i, member in enumerate(members):
        if type(member["size"]) is not int or member["size"] <= 0:
            raise ValueError("Invalid member size")
        chunk = raw[offset:offset + member["size"]]
        if hashlib.sha256(chunk).hexdigest() != member["sha256"]:
            raise ValueError("Bundle member digest changed")
        offset += len(chunk)
        path = work / f"{i}.patch"
        path.write_bytes(chunk)
        paths.append(path)
    if not paths or offset != len(raw):
        raise ValueError("Invalid bundle lengths")
    staged = work / "source"
    shutil.copytree(source, staged)
    applied, _ = batch["apply_group"](staged, work, paths, log)
    if applied != expected["source"]:
        raise ValueError("Untraced source differs from candidate")
    return staged


def probe_hash(folder):
    return hashlib.sha256((folder / "libmeterprobe.so").read_bytes()).hexdigest()


def restore(saved, folder, prior):
    for name in [*runner_files(saved), "libmeterprobe.so"]:
        shutil.copyfile(saved / name, folder / name)
    if runner_hash(folder) != prior["runner"] or probe_hash(folder) != prior.get("probe"):
        raise ValueError("Missing or mismatched runner or native probe digest")
    if count(saved) != prior["instructions"]:
        raise ValueError("Saved measurement and raw count differ")


def identity(row):
    return row["source"], tuple(sorted(row["settings"].items()))


def reuse_index(summary, base, version):
    rows = replay_rows(summary, base, version)
    for key in ("input", "binary"):
        if summary["control"][key] != base[key]:
            raise ValueError(f"Different cached {key}")
    index = {}
    for key, row in rows.items():
        if key != "control" and not key.isdecimal():
            raise ValueError("Invalid saved trial id")
        if "error" in row:
            continue
        target = identity(row)
        if target in index:
            raise ValueError("Ambiguous saved measurements for this source and settings")
        index[target] = row
    return index


def pool_measurements(paths, base, version):
    """Index each compatible archive separately. Never choose a run by its score."""
    pool = {}
    for path in paths:
        summary = json.loads((path / "summary.json").read_text())
        for key, row in reuse_index(summary, base, version).items():
            pool.setdefault(key, (path / row["id"], row))
    return pool


def reuse(saved, folder, prior, expected, row):
    if identity(prior) != identity(expected) or ("fuel" in expected and prior["fuel"] != expected["fuel"]):
        raise ValueError("Cached source, settings or fuel differ from candidate")
    restore(saved, folder, prior)
    for name in ("stdout", "stderr", "count"):
        shutil.copyfile(saved / name, folder / name)
    check_report((folder / "stdout").read_text(), dict(expected, fuel=prior["fuel"]))
    if count(folder) != prior["instructions"]:
        raise ValueError("Copied count differs from original")
    row.update({k: prior[k] for k in ("source", "binary", "runner", "probe", "settings", "fuel", "instructions")})
    row["reused"] = prior.get("reused", str(saved.resolve()))
    return row


def run_pass(folder, command, env, expected, prefix=""):
    output = folder / (prefix + "stdout")
    with output.open("x") as stdout, (folder / (prefix + "stderr")).open("x") as stderr:
        subprocess.run(command, cwd=folder, env=env, stdout=stdout, stderr=stderr, check=True)
    return check_report(output.read_text(), expected)


def measure(row, args, base, source, binary, meter, prior=None, cache=None):
    folder = args.output / row["id"]
    folder.mkdir()
    with (folder / "log").open("x") as log, tempfile.TemporaryDirectory(dir=folder) as tmp:
        try:
            expected = base
            staged = None
            if prior is not None:
                restore(args.batch / row["id"], folder, prior)
                expected = dict(settings=prior["settings"], counts=base["counts"])
                if row["id"] == "control":
                    expected["fuel"] = base["fuel"]
                elif args.repeat_input:
                    expected["fuel"] = prior["fuel"]
                row.update({k: prior[k] for k in ("source", "binary", "runner", "probe", "settings")})
            elif row["id"] != "control":
                trial = args.batch / row["id"]
                expected = trial_input(trial, getattr(args, "prepared", False))
                trace["compare"](base, expected)
                if "patch" in expected:
                    staged = stage_trial(trial, expected, source, Path(tmp), log)
                elif expected["source"] != base["source"]:
                    raise ValueError("Unexpected source change")
            env = dict(os.environ, DOTNET_PROCESSOR_COUNT="1", DOTNET_TieredCompilation="0",
                       DOTNET_GCRegionRange="0x400000000", TMPDIR=tmp)
            for key, value in expected["settings"].items():
                if key == "DIRECT_UNFOLD" or trace["settings"](f"{key}={value}") != [{key: value}]:
                    raise ValueError(f"Unsupported untraced setting {key}")
                env["DIESIS_" + key] = str(value)
            if cache:
                hit = cache.get(identity(expected))
                if hit:
                    saved, prior_row = hit
                    return reuse(saved, folder, prior_row, expected, row)
                if args.cache_only:
                    raise LookupError(f"No saved measurement for {identity(expected)}")
                if staged is None:
                    # A new setting uses the validated control runner unchanged.
                    control = cache[identity(base)][1]
                    restore(meter, folder, control)
                    row.update(source=base["source"], settings=expected["settings"],
                               **{k: control[k] for k in ("runner", "binary", "probe")})
            if staged is not None:
                binary = build(staged, base["lean"], log)
            if prior is None and (not cache or staged is not None):
                for name in ("Meter.dll", "Meter.deps.json", "libmeterprobe.so"):
                    shutil.copyfile(meter / name, folder / name)
                for dll in binary.glob("*.dll"):
                    shutil.copyfile(dll, folder / dll.name)
                shutil.copyfile(binary / "diesis.runtimeconfig.json", folder / "Meter.runtimeconfig.json")
                row.update(source=expected["source"], binary=trace["fingerprint"](binary), runner=runner_hash(folder),
                           settings=expected["settings"], probe=probe_hash(folder))
            command = ["dotnet", "Meter.dll", args.session / "sample.ndjson"]
            if args.preflight:
                row["preflight_fuel"] = run_pass(folder, command, env, expected, "preflight.")
                expected = dict(expected, fuel=row["preflight_fuel"])
            if not args.check_only:
                command[:0] = [args.valgrind, "--tool=cachegrind", "--smc-check=all",
                               "--aspace-minaddr=0x100000000", "--instr-at-start=no",
                               "--cachegrind-out-file=count"]
            row["fuel"] = run_pass(folder, command, env, expected)
            if not args.check_only:
                row["instructions"] = count(folder)
        except Exception as exc:
            traceback.print_exc(file=log)
            row["error"] = str(exc)
            output = folder / "stdout"
            if not output.is_file():
                output = folder / "preflight.stdout"
            if output.is_file():
                with output.open(errors="replace") as report:
                    for line in report:
                        if "!! FIRST FAILURE:" in line:
                            row["first_failure"] = line.strip()
                            break
    return row


def replay_rows(summary, base, version):
    if summary["version"] != version:
        raise ValueError("Use the measured Valgrind version")
    for k in ("source", "lean", "instrument"):
        if base[k] != summary["control"][k]:
            raise ValueError(f"Different replay {k}")
    rows = {r["id"]: r for r in summary["results"]}
    if len(rows) != len(summary["results"]):
        raise ValueError("Duplicate measurement id")
    control = rows["control"]
    if "error" in control or control["settings"] or control["source"] != base["source"]:
        raise ValueError("Invalid saved control")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("session", type=Path)
    parser.add_argument("batch", type=Path)
    parser.add_argument("output", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--revision", help="commit matching the frozen source")
    mode.add_argument("--replay", action="store_true",
                      help="run a trusted measurement directory on this session without compiling")
    parser.add_argument("--check-only", action="store_true",
                        help="with --replay, check both passes natively without collecting instructions")
    parser.add_argument("--preflight", action="store_true",
                        help="check fresh runners natively before paying for Cachegrind")
    parser.add_argument("--reuse", type=Path, action="append", default=[],
                        help="reuse trusted measurements in the given order (repeatable)")
    parser.add_argument("--reuse-control", type=Path,
                        help="with --replay, reuse only a verified control from the target sample")
    parser.add_argument("--cache-only", action="store_true", help="report misses without building or running trials")
    parser.add_argument("--jobs", type=trace["positive"], required=True)
    parser.add_argument("--ids", nargs="+", help="measure these successful trial ids plus the control")
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--include", type=Path, default=Path("/usr/include"))
    args = parser.parse_args()
    args.session = args.session.resolve()
    args.output = args.output.resolve()
    if args.check_only and not args.replay:
        parser.error("--check-only requires --replay")
    if args.reuse_control and (not args.replay or args.check_only
                               or args.output.is_relative_to(args.reuse_control.resolve())):
        parser.error("--reuse-control needs a measured replay outside the control archive")
    if args.preflight and (args.check_only or args.cache_only):
        parser.error("--preflight requires a fresh measurement")
    if args.cache_only and not args.reuse:
        parser.error("--cache-only needs --reuse")
    if args.reuse and (args.replay or any(args.output.is_relative_to(p.resolve()) for p in args.reuse)):
        parser.error("Use --reuse with a trace batch and output outside the prior measurement")
    if any(args.output.is_relative_to(p) for p in (trace["ROOT"], args.session, args.batch.resolve())):
        parser.error("Use fresh output outside the checkout, session and batch")
    if any(k.startswith("DIESIS_") for k in os.environ):
        parser.error("Unset DIESIS_* overrides")
    summary = json.loads((args.batch / "summary.json").read_text())
    args.prepared = summary.get("format") == "diesis-sources-v1"
    if args.check_only:
        version = summary["version"]
    elif args.cache_only:
        version = json.loads((args.reuse[0] / "summary.json").read_text())["version"]
    else:
        args.valgrind = shutil.which(args.valgrind)
        if not args.valgrind:
            parser.error("Cannot find Valgrind")
        args.valgrind = os.path.abspath(args.valgrind)
        version = subprocess.check_output([args.valgrind, "--version"], text=True).strip()
    with (args.session / "lock").open() as lock, tempfile.TemporaryDirectory() as tmp:
        fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        base = batch["control"](args.session)
        saved = {}
        if args.replay:
            saved = replay_rows(summary, base, version)
            args.repeat_input = base["input"] == summary["control"]["input"]
        else:
            for k in ("input", "source", "binary", "instrument", "lean"):
                if base[k] != summary["control"][k]:
                    raise ValueError(f"Different batch control {k}")
        rows = [dict(id="control", label="control")]
        for row in summary["results"]:
            if args.replay and row["id"] == "control":
                continue
            if "error" not in row and (not args.ids or row["id"] in args.ids):
                if not row["id"].isdecimal() or any(r["id"] == row["id"] for r in rows):
                    raise ValueError("Invalid trial id")
                rows.append({k: row[k] for k in ("id", "label", "full", "omitted") if k in row})
        if len(rows) == 1 or (args.ids and set(args.ids) != {r["id"] for r in rows[1:]}):
            raise ValueError("Select successful trial ids from this batch")
        work = Path(tmp)
        source = work / "source"
        binary = meter = None
        if not args.replay:
            source.mkdir()
            rev = args.revision or base["revision"]
            info = trace["snapshot"](source, None if rev == "worktree" else rev)
            if info["source"] != base["source"]:
                raise ValueError("Use --revision to match the frozen control")
        cache = None
        if args.reuse:
            cache = pool_measurements(args.reuse, base, version)
            print("Screen only · reusing earlier measurements · repeat fresh before accepting")
        if args.reuse_control:
            archive = json.loads((args.reuse_control / "summary.json").read_text())
            prior = replay_rows(archive, base, version)["control"]
            if any(archive["control"][k] != base[k] for k in ("input", "binary")):
                raise ValueError("Control archive belongs to a different target session")
            if any(prior[k] != saved["control"][k] for k in ("runner", "probe")):
                raise ValueError("Different replay control runner or probe")
            # Validate the requested control even though its runner won't execute.
            restore(args.batch / "control", work, saved["control"])
        args.output.mkdir(mode=0o700)
        # A reader can identify the input and queued slots before the first
        # count finishes. Only summary.json is a reusable measurement archive.
        schedule = dict(version=version, check_only=args.check_only, trials=rows,
                        **{k: base[k] for k in ("input", "lean", "counts", "fuel", "source")})
        planned = args.output / "schedule.tmp"
        planned.write_text(json.dumps(schedule, indent=2))
        planned.rename(args.output / "schedule.json")
        if cache:
            meter = args.output / "control"
            meter.mkdir()
            saved_control, prior_control = cache[identity(base)]
            reuse(saved_control, meter, prior_control, base, rows[0])
        elif args.reuse_control:
            folder = args.output / "control"
            folder.mkdir()
            expected = dict(base, settings=base.get("settings", {}))
            reuse(args.reuse_control.resolve() / "control", folder, prior, expected, rows[0])
        elif not args.replay:
            with (args.output / "build.log").open("x") as log:
                binary = build(shutil.copytree(source, work / "control"), base["lean"], log)
                meter = harness(work, args.include, log)
        with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool, (args.output / "results.jsonl").open("x") as log:
            if "reused" in rows[0]:
                print(json.dumps(rows[0]), file=log, flush=True)
            jobs = [pool.submit(measure, r, args, base, source, binary, meter, saved.get(r["id"]), cache)
                    for r in rows if "reused" not in r]
            for job in futures.as_completed(jobs):
                row = job.result()
                print(json.dumps(row), file=log, flush=True)
                print(row["id"], row.get("first_failure") or row.get("error") or row.get("instructions", "accepted"),
                      "reused" if "reused" in row else "", flush=True)
    if args.check_only:
        # Keep this outside the measurement archive format and discovery paths.
        with (args.output / "checks.json").open("x") as stream:
            json.dump(dict(batch=str(args.batch.resolve()), input=base["input"], lean=base["lean"],
                           counts=base["counts"], results=rows), stream, indent=2)
        return int(any("error" in r for r in rows))
    control = rows[0].get("instructions")
    if control:
        for r in rows:
            if "instructions" in r:
                r["delta"] = dict(instructions=r["instructions"] - control)
                projection = standings(base, version, r["instructions"])
                if projection:
                    r["projection"] = projection
        batch["compare_groups"](rows)
        print("Warm guest instructions · negative saves instructions")
        for r in sorted((x for x in rows if "delta" in x), key=lambda x: x["instructions"]):
            note = f" ({r['vs_full']['instructions']:+,} vs full)" if "vs_full" in r else ""
            if "reused" in r:
                note += " [reused]"
            print(f"{r['id']} {r['instructions']:15,} {100*r['delta']['instructions']/control:+8.3f}% {r['label']}{note}")
        if "projection" in rows[0]:
            print("Mathlib estimates from Diesis 1.1.0 and 1.2.0 · assumes correct verdicts · "
                  f"hypothetical first {FIRST_MATHLIB / 1e9:.2f}B")
            print(f"Model threshold for first is ≤{rows[0]['projection']['first_max_sample']:,} warm instructions")
            for r in rows:
                if (p := r.get("projection")):
                    target = (f" · {p['next_combined']} at ≤{p['next_max_sample']:,} warm instructions"
                              if p["next_combined"] else "")
                    print(r["id"], comparison(p) + target)
    data = dict(control={k: base[k] for k in ("input", "source", "binary", "instrument", "lean")},
                version=version, results=rows)
    if args.replay:
        original = summary.get("replay", {}).get("original", summary["control"])
        data["replay"] = dict(path=str(args.batch.resolve()), original=original,
                              counts=base["counts"], fuel=base["fuel"])
    (args.output / "summary.json").write_text(json.dumps(data, indent=2))
    return int(any("error" in r for r in rows))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Measurement failed. {exc}")
