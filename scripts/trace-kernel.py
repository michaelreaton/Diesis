#!/usr/bin/env python3
"""Trace V5 value creation and conversion in a temporary build. See docs/kernel-tracing.md."""

import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
# Attribute a construction to the innermost active method in this list.
# Methods inlined by the JIT still participate. This is not a stack sample.
SCOPES = (
    "InferAppSpecialized", "InferRemaining", "EvalTelescopeReturn", "EvalPat",
    "ConvertBinderMiss", "UnfoldVisible", "IsDefEq", "TryWhnfStep", "TypeOf",
    "EvalCompound", "EvalNeutral", "EvalApp", "CheckTermCore", "EvalSingleBind",
    "EvalRev", "Eval", "ExecTelePlanCore", "ApplyMany", "ConstantSpineType",
)

TRACE = Path(__file__).with_name("KernelTrace.cs")
FIELDS = {
    "value": ["created"],
    "edge": ["calls", "created", "burns", "traversals"],
    "shape": ["created", "open", "local_args", "one_slot_only", "compared",
              "pairs", "expanded", "same_head", "one_difference", "last_only"],
}


def inject(path, marker, extra):
    text = path.read_text()
    if text.count(marker) != 1:
        raise ValueError(f"Expected a single trace point in {path.name} at {marker!r}")
    path.write_text(text.replace(marker, marker + "\n        " + extra))


SETTINGS = {
    "RUN_TERMS": 2**31 - 1,
    "EARLY_ARGUMENT_STEPS": 2**63 - 1,
    "PROOF_ARGUMENTS": 1,
    "DIRECT_UNFOLD": 1,
}


def instrument(src):
    core = src / "Diesis.Core"
    enum = "\ninternal enum TraceSite { Other, " + ", ".join(SCOPES) + ", Count }\n"
    (core / "KernelTrace.cs").write_text(TRACE.read_text() + enum)
    inject(src / "Diesis.Cli/CheckExport.cs", "tc.ReserveBuiltins(BuiltinNamesOf(file.Names));",
           "KernelTrace.Names = file.Names;")
    path = core / "ValueStore.cs"
    inject(path, "private uint AllocVal()\n    {", "Allocations++;")
    text = path.read_text()
    text, sites = re.subn(
        r"Nodes\[(id|valId)\] = new ValNode\s*\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\};",
        r"\g<0>\n                CountValue(\1);", text)
    if not sites or sites != text.count("= new ValNode\n"):
        raise ValueError("Review ValueStore construction sites before profiling")
    path.write_text(text)
    inject(core / "ValueChecker.cs", "private void Burn()\n    {", "ValueStore.Active.Burns++;")
    inject(core / "ValueChecker.cs", "private void CountTraverse()\n    {", "ValueStore.Active.Traversals++;")
    inject(core / "ValueChecker.DefEq.cs", "private bool IsDefEq(uint t, uint s)\n    {", "_store.TracePair(t, s);")
    inject(core / "ValueChecker.DefEq.cs", "private bool IsDefEqBody(uint t, uint s)\n    {", "_store.TraceExpanded(t, s);")

    # Give the diagnostic binary both sides of the direct unfolding experiment.
    whnf = core / "ValueChecker.Whnf.cs"
    marker = "if (appliedLambda && Call(defRoot, spineLen)"
    text = whnf.read_text()
    if marker in text:
        whnf.write_text(text.replace(marker, "if (KernelTrace.DirectUnfold && appliedLambda && Call(defRoot, spineLen)"))

    # Some declarations share one body across conditional method signatures.
    method = re.compile(
        r"    private (?:bool|uint|void) (" + "|".join(SCOPES) +
        r")(?:<\w+>)?\([^{};]*?\)(?:\s+where [^\n]+)?\n(?:#elif DIESIS_V2\n[^{};]+?#endif\n)?    \{\n")
    seen = set()
    for path in core.glob("ValueChecker*.cs"):
        text = path.read_text()
        seen.update(method.findall(text))
        path.write_text(method.sub(r'\g<0>        using var trace = new ValueStore.TraceScope(TraceSite.\1);\n', text))
    if set(SCOPES) - seen:
        raise ValueError(f"Missing census methods {set(SCOPES) - seen}")


def snapshot(work, revision):
    inputs = ["src", "global.json", "Directory.Build.props", ".editorconfig"]
    if revision:
        rev = subprocess.check_output(
            ["git", "rev-parse", "--verify", "--end-of-options", revision + "^{commit}"],
            cwd=ROOT, text=True).strip()
        archive = subprocess.check_output(["git", "archive", rev, *inputs], cwd=ROOT)
        with tarfile.open(fileobj=io.BytesIO(archive)) as files:
            files.extractall(work, filter="data")
    else:
        rev = "worktree"
        paths = subprocess.check_output(
            ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", *inputs],
            cwd=ROOT).split(b"\0")
        for item in filter(None, paths):
            path = Path(os.fsdecode(item))
            if (ROOT / path).is_file():
                (work / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / path, work / path)
    return {"revision": rev, "source": fingerprint(work)}


def fingerprint(work):
    digest = hashlib.sha256()
    for path in sorted(work.rglob("*")):
        if path.is_file():
            digest.update(os.fsencode(path.relative_to(work)) + b"\0")
            digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def sync_sources(staged, session):
    # A new file set or project configuration needs a clean build graph.
    # Keep stable paths and mtimes for unchanged files within each graph.
    paths = [path.relative_to(staged) for path in sorted(staged.rglob("*")) if path.is_file()]
    layout = hashlib.sha256()
    for path in paths:
        layout.update(os.fsencode(path) + b"\0")
        if path.suffix != ".cs":
            layout.update(hashlib.sha256((staged / path).read_bytes()).digest())
    work = session / layout.hexdigest()
    for path in paths:
        dest = work / path
        contents = (staged / path).read_bytes()
        if dest.exists() and dest.read_bytes() == contents:
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(contents)
    return work


def build_trace(staged, lean, session=None):
    instrument(staged / "src")
    work = sync_sources(staged, session) if session else staged
    # Source trials execute only after this build succeeds.
    args = ["dotnet", "build", "src/Diesis.Cli", "-c", "Release", "--disable-build-servers",
            "-p:DiesisV5=true", f"-p:LeanVersion={lean}", "-o", "out"]
    if session:
        args.append("-p:RunAnalyzers=false")
        if (work / ".restored").exists():
            args.append("--no-restore")
    build = subprocess.run(args, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if build.returncode:
        raise ValueError(build.stdout)
    if session:
        (work / ".restored").touch()
    return work / "out"


def execute(binary, export, settings):
    env = dict(os.environ, DOTNET_PROCESSOR_COUNT="1", DOTNET_TieredCompilation="0")
    env.update({"DIESIS_" + k: str(v) for k, v in settings.items()})
    run = subprocess.run([
        "dotnet", "diesis.dll", "--check-export", str(export.resolve()), "--jobs", "1",
    ], cwd=binary, env=env,
        stdout=subprocess.PIPE, text=True)
    if run.returncode:
        raise ValueError("\n".join(line for line in run.stdout.splitlines() if not line.startswith("TRACE "))[-2000:])
    return run.stdout


def parse(text):
    def number(pattern):
        match, = re.findall(pattern, text, re.M)
        return int(match.replace(",", ""))

    counts = [number(rf"^{field} +([0-9,]+)") for field in ("Checked", "Assumed", "Failed", "Budget")]
    if counts[2:] != [0, 0] or len(re.findall("^VERDICT +accepted", text, re.M)) != 1:
        raise ValueError("Trace requires one accepted check with no failures or budget declines")
    data = {group: {} for group in FIELDS}
    data["counts"] = counts
    data["fuel"] = number(r"^  WORK: fuel burned ([0-9,]+),")
    for line in text.splitlines():
        if not line.startswith("TRACE "):
            continue
        _, group, key, *values = line.split()
        if group == "total":
            data["created"] = int(key)
            data["uses"] = dict(zip(("neither", "nested", "compared", "both"), map(int, values), strict=True))
            continue
        if group == "shape":
            head, arity, encoded = key.split("/", 2)
            name = base64.b64decode(encoded, validate=True).decode()
            key = f"{name}/{arity} #{head}"
        if key in data[group]:
            raise ValueError(f"Repeated trace row {key}")
        data[group][key] = dict(zip(FIELDS[group], map(int, values), strict=True))
    validate(data)
    return data


def validate(data):
    apps = sum(row["created"] for key, row in data["value"].items() if key.endswith("/NeuApp"))
    uses = data["uses"]
    if data["counts"][2:] != [0, 0]:
        raise ValueError("Failed checks cannot form a baseline")
    if (not data["created"] or any(value < 0 for value in uses.values())
            or any(sum(r["created"] for r in data[g].values()) != data["created"] for g in ("edge", "value"))
            or sum(uses.values()) != apps or sum(r["created"] for r in data["shape"].values()) != apps
            or sum(r["compared"] for r in data["shape"].values()) != uses["compared"] + uses["both"]):
        raise ValueError("Incomplete trace or inconsistent construction counts")


def compare(before, after):
    validate(before)
    for key in ("instrument", "lean", "input", "counts"):
        if before[key] != after[key]:
            raise ValueError(f"Cannot compare traces with different {key}")


def report(data, baseline, top):
    if baseline is not None:
        compare(baseline, data)
    if data.get("settings"):
        print("Overrides", data["settings"])
    print(f"V5  Lean {data['lean']}  {data['revision']}  source {data['source'][:12]}  input {data['input'][:12]}")
    print(f"Accepted  {data['counts'][0]:,} checked  {data['counts'][1]:,} assumed")
    for key in ("created", "fuel"):
        n = data[key]
        change = ""
        if baseline is not None:
            delta = n - baseline[key]
            change = f"  ({delta:+,})"
        print(f"{key:8} {n:14,}{change}")
    print("Application uses  " + "  ".join(f"{k} {v:,}" for k, v in data["uses"].items()))

    def table(title, group, metric, *extras):
        rows = data[group]
        old = baseline[group] if baseline is not None else {}
        def delta(k):
            return rows.get(k, {}).get(metric, 0) - old.get(k, {}).get(metric, 0)
        keys = sorted(rows.keys() | old.keys(), key=lambda k: (-abs(delta(k)), k))
        fields = (metric, *extras)
        change = "       change" if baseline is not None else ""
        print(f"\n{title}\n" + " ".join(f"{field:>14}" for field in fields) + change)
        for key in keys[:top]:
            if not delta(key):
                print("  No further changes" if baseline is not None else "  No further events")
                break
            numbers = " ".join(f"{rows.get(key, {}).get(field, 0):14,}" for field in fields)
            change = f"{delta(key):+13,}" if baseline is not None else ""
            print(f"{numbers}{change}  {key!s}" if key.isprintable() else f"{numbers}{change}  {key!r}")

    table("New values by scope and kind", "value", "created")
    table("Exclusive work by caller and callee", "edge", "burns", "calls", "traversals", "created")
    table("Traversals by caller and callee", "edge", "traversals", "calls", "created")
    table("Application heads and arities", "shape", "created", "open", "local_args", "one_slot_only")
    table("Comparisons past the cache, by left application", "shape", "expanded",
          "pairs", "same_head", "one_difference", "last_only")


def positive(raw):
    value = int(raw)
    if value <= 0:
        raise argparse.ArgumentTypeError("Expected a positive number")
    return value


def settings(raw):
    if not raw:
        return [{}]
    key, sep, values = raw.partition("=")
    if not sep or key not in SETTINGS:
        raise ValueError("Expected SETTING=number for one of " + ", ".join(SETTINGS))
    numbers = [int(n) for n in values.split(",")]
    if any(not 0 <= n <= SETTINGS[key] for n in numbers):
        raise ValueError(f"{key} must be between 0 and {SETTINGS[key]}")
    return [{key: n} for n in numbers]


def run(args, session=None, options=None):
    start = time.monotonic()
    baseline = json.loads(args.baseline.read_text()) if args.baseline else None
    with tempfile.TemporaryDirectory(prefix="diesis-trace-") as tmp:
        work = Path(tmp)
        frozen = session and not args.export and not args.build
        data = {} if frozen else snapshot(work, args.revision)
        export = args.export
        if session:
            sample = session / "sample.ndjson"
            if export is None:
                export = sample
                baseline = json.loads((session / "control.json").read_text())
                if baseline["root"] != str(ROOT):
                    raise ValueError("Session belongs to another checkout")
                args.lean = baseline["lean"]
            elif not args.prefix:
                shutil.copyfile(export, sample)
                export = sample
            data["root"] = str(ROOT)
        if args.prefix:
            export = (session or work) / "sample.ndjson"
            screen = runpy.run_path(str(TRACE.with_name("screen-kernels.py")))
            screen["prefix"](args.export, export, args.prefix)
        with export.open("rb") as stream:
            data["input"] = hashlib.file_digest(stream, "sha256").hexdigest()
        data["lean"] = args.lean or "4.38.0-rc1"
        data["instrument"] = hashlib.sha256(TRACE.read_bytes() + Path(__file__).read_bytes()).hexdigest()
        if baseline is not None:
            for field in ("input", "lean", "instrument"):
                if data[field] != baseline[field]:
                    raise ValueError(f"Cannot compare traces with different {field}")
        if frozen:
            if options and "DIRECT_UNFOLD" in options and not baseline["direct_unfold"]:
                raise ValueError("This revision lacks the direct unfolding experiment")
            binary = session / "frozen"
            if fingerprint(binary) != baseline["binary"]:
                raise ValueError("Frozen binary changed")
            data.update({k: baseline[k] for k in ("source", "revision", "binary")})
            print("Frozen control, no build")
        else:
            data["direct_unfold"] = "if (appliedLambda && Call(defRoot, spineLen)" in (
                work / "src/Diesis.Core/ValueChecker.Whnf.cs").read_text()
            binary = build_trace(work, data["lean"], session)
            data["binary"] = fingerprint(binary)
            if session and baseline is None:
                shutil.copytree(binary, session / "frozen")
        data["settings"] = options or {}
        data.update(parse(execute(binary, export, data["settings"])))
    report(data, baseline, args.top)
    if session and baseline is None:
        with (session / "control.json").open("x") as output:
            json.dump(data, output)
    if args.save:
        with args.save.open("x") as output:
            json.dump(data, output, ensure_ascii=False, indent=2)
            output.write("\n")
    elapsed = time.monotonic() - start
    if session:
        entry = {key: data[key] for key in ("source", "revision", "created", "fuel", "counts", "uses")}
        entry.update(seconds=round(elapsed, 2), label=args.label, settings=data["settings"], binary=data["binary"])
        with (session / "trials.jsonl").open("a") as log:
            print(json.dumps(entry), file=log)
    print(f"Trace took {elapsed:.2f}s total. Measure speed separately without tracing.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, nargs="?", help="omit to reuse an initialized session")
    parser.add_argument("--revision", help="build a commit instead of current working files")
    parser.add_argument("--lean", help="Lean profile (default 4.38.0-rc1)")
    parser.add_argument("--prefix", type=positive, help="first N declarations of a compact export")
    parser.add_argument("--save", type=Path, help="write all rows to a new JSON file")
    parser.add_argument("--inspect", type=Path, help="read saved results without running the checker")
    parser.add_argument("--baseline", type=Path, help="rank changes against a saved trace")
    parser.add_argument("--session", type=Path, help="reuse a frozen sample, control and incremental build")
    parser.add_argument("--build", action="store_true", help="explicitly rebuild an edited source trial in a session")
    parser.add_argument("--set", help="test a runtime setting on the frozen binary, e.g. RUN_TERMS=4194304,7340032")
    parser.add_argument("--label", help="describe this idea in the session log")
    parser.add_argument("--top", type=positive, default=8, help="rows per table")
    args = parser.parse_args()
    if args.inspect:
        if any((args.export, args.lean, args.prefix, args.save, args.session, args.build, args.set, args.label, args.revision)):
            parser.error("--inspect accepts only --baseline and --top")
        data = json.loads(args.inspect.read_text())
        validate(data)
        before = json.loads(args.baseline.read_text()) if args.baseline else None
        return report(data, before, args.top)
    if args.save and args.save.exists():
        parser.error(f"Output already exists at {args.save}")
    if args.build and (not args.session or args.export or args.set):
        parser.error("--build is only for source edits in an initialized session")
    if args.set and (not args.session or args.export):
        parser.error("--set needs an initialized session")
    if args.session is None:
        if not args.export or args.label:
            parser.error("Supply an export. Labels require --session")
        return run(args)
    import fcntl
    session = args.session.resolve()
    if session.is_relative_to(ROOT) or args.baseline:
        parser.error("Use a private session directory outside the checkout and omit --baseline")
    if any(key.startswith("DIESIS_") for key in os.environ):
        parser.error("Unset DIESIS_* overrides for comparable session runs")
    if args.export:
        session.mkdir(mode=0o700)
    elif args.revision and not args.build:
        parser.error("Use --build with --revision to test other source")
    elif args.prefix or args.lean:
        parser.error("The session fixes the input and Lean version at initialization")
    with (session / "lock").open("x" if args.export else "r") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        trials = settings(args.set)
        if len(trials) > 1 and args.save:
            parser.error("--save requires a single trial")
        for options in trials:
            try:
                run(args, session, options)
            except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
                with (session / "trials.jsonl").open("a") as log:
                    print(json.dumps(dict(label=args.label, settings=options, failed=type(error).__name__)), file=log)
                raise


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Trace failed. {error}")
