#!/usr/bin/env python3
"""Compare V5 experiments in parallel or estimate a shortcut from recorded events."""

import argparse
import concurrent.futures as futures
from contextlib import redirect_stdout
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
import traceback

SCRIPT = Path(__file__).with_name("trace-kernel.py")
trace = runpy.run_path(str(SCRIPT))


def estimate(events, rate, saved, cost):
    """Rate in percent. All costs must be in the same units."""
    if not (0 <= rate <= 100 and math.isfinite(saved) and saved > 0 and math.isfinite(cost) and cost >= 0):
        raise ValueError("Expected a hit rate in [0,100], positive saving and nonnegative probe cost")
    return events * (rate / 100 * saved - cost), 100 * cost / saved


IDENTITY = ("input", "instrument", "lean", "counts")


def edges(path):
    data = json.loads(path.read_text())
    if data.get("format") != "diesis-edges-v1":
        trace["validate"](data)
    result = {k: data[k] for k in (*IDENTITY, "source", "binary", "edge")}
    if result["counts"][2:] != [0, 0] or not result["edge"]:
        raise ValueError("Invalid edge index")
    for row in result["edge"].values():
        for key in trace["FIELDS"]["edge"]:
            if type(row[key]) is not int or row[key] < 0:
                raise ValueError("Invalid edge count")
    return dict(result, format="diesis-edges-v1")


def index(args):
    data = edges(args.report)
    with args.output.open("x") as stream:
        json.dump(data, stream)


def offline(args):
    data = edges(args.report)
    n = data["edge"].get(args.edge, {}).get(args.metric, 0)
    if not n:
        raise ValueError("No events for that edge and metric")
    rate = args.hit_rate
    if args.candidate:
        other = edges(args.candidate)
        for key in IDENTITY:
            if data[key] != other[key]:
                raise ValueError(f"Different {key} in candidate")
        remaining = other["edge"].get(args.edge, {}).get(args.metric, 0)
        if remaining > n:
            raise ValueError(f"Candidate added {remaining - n:,} events on this edge")
        rate = 100 * (n - remaining) / n
        print(f"Observed {n - remaining:,} fewer events on this edge · check for work moved elsewhere")
    net, threshold = estimate(n, rate, args.saved, args.cost)
    print(f"Model only · {n:,} {args.metric} · {rate:.3f}% avoided · break-even {threshold:.3f}%")
    print(f"Estimated instructions saved {net:+,.0f}")
    print(f"Maximum affordable cost per event {rate / 100 * args.saved:.3f} instructions")
    if args.instructions:
        print(f"Estimated share of supplied baseline {100 * net / args.instructions:+.3f}%")


def totals(data):
    edges = data["edge"].values()
    return dict(created=data["created"], fuel=data["fuel"],
                calls=sum(r["calls"] for r in edges), traversals=sum(r["traversals"] for r in edges))


def changes(before, after, metric, selected):
    for key in IDENTITY:
        if before[key] != after[key]:
            raise ValueError(f"Different {key} in candidate")
    old, new = before["edge"], after["edge"]
    delta = {k: new.get(k, {}).get(metric, 0) - old.get(k, {}).get(metric, 0)
             for k in old.keys() | new.keys()}
    target = sum(delta[k] for k in selected)
    outside = {k: n for k, n in delta.items() if k not in selected and n > 0}
    worst = min(outside, key=lambda k: (-outside[k], k)) if outside else None
    return target, sum(delta.values()) - target, worst, outside.get(worst, 0)


def focus(args):
    summary = json.loads((args.output / "summary.json").read_text())
    base = edges(args.control)
    for key, value in summary["control"].items():
        if base[key] != value:
            raise ValueError(f"Batch control mismatch for {key}")
    selected = set(args.edge)
    missing = selected - base["edge"].keys()
    if missing:
        raise ValueError(f"Unknown control edges {sorted(missing)}")
    ranked = []
    for row in summary["results"]:
        trial_id = row["id"]
        if not trial_id.isdecimal():
            raise ValueError("Invalid trial id")
        if "error" in row:
            print(trial_id, "FAILED", row["label"])
            continue
        after = edges(args.output / trial_id / "trace.json")
        target, other, worst, increase = changes(base, after, args.metric, selected)
        if args.metric in row["delta"] and target + other != row["delta"][args.metric]:
            raise ValueError(f"Summary mismatch in trial {trial_id}")
        ranked.append((target, other, trial_id, row["label"], worst, increase))
    print(args.metric, "· negative saves work · sorted by selected edges")
    print(" ID     selected   elsewhere       total    trial and largest increase elsewhere")
    for target, other, trial_id, label, worst, increase in sorted(ranked):
        note = f"  {worst} {increase:+,}" if worst else ""
        print(f"{trial_id} {target:+12,}{other:+12,}{target + other:+12,}    {label}{note}")


def control(session):
    data = json.loads((session / "control.json").read_text())
    trace["validate"](data)
    with (session / "sample.ndjson").open("rb") as stream:
        sample = hashlib.file_digest(stream, "sha256").hexdigest()
    checks = dict(root=str(trace["ROOT"]), input=sample, binary=trace["fingerprint"](session / "frozen"),
                  instrument=hashlib.sha256(trace["TRACE"].read_bytes() + SCRIPT.read_bytes()).hexdigest())
    for key, expected in checks.items():
        if data[key] != expected:
            raise ValueError(f"Session mismatch for {key}")
    return data


def sample(args):
    """Freeze another input using the same diagnostic build."""
    session, output = args.session.resolve(), args.output.resolve()
    if output.is_relative_to(session) or output.is_relative_to(trace["ROOT"]):
        raise ValueError("Use fresh output outside the checkout and original session")
    if any(k.startswith("DIESIS_") for k in os.environ):
        raise ValueError("Unset DIESIS_* overrides")
    with (session / "lock").open() as lock:
        fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        base = control(session)
        if base["settings"]:
            raise ValueError("Start with a control session without overrides")
        output.mkdir(mode=0o700)
        data = {k: base[k] for k in ("root", "lean", "source", "revision", "instrument",
                                     "binary", "direct_unfold", "settings")}
        binary = shutil.copytree(session / "frozen", output / "frozen")
    if trace["fingerprint"](binary) != data["binary"]:
        raise ValueError("Frozen binary changed during copy")
    export = output / "sample.ndjson"
    if args.prefix:
        screen = runpy.run_path(str(SCRIPT.with_name("screen-kernels.py")))
        screen["prefix"](args.export, export, args.prefix)
    else:
        shutil.copyfile(args.export, export)
    with export.open("rb") as stream:
        data["input"] = hashlib.file_digest(stream, "sha256").hexdigest()
    data.update(trace["parse"](trace["execute"](binary, export, {})))
    with (output / "control.json").open("x") as report:
        json.dump(data, report)
    (output / "lock").touch(exist_ok=False)
    print(f"Frozen {data['lean']} · {data['counts'][0]:,} checked · {data['fuel']:,} fuel · {output}")


def previous(path, base):
    """Index successful results from an explicitly supplied, trusted batch."""
    if not path:
        return {}
    summary = json.loads((path / "summary.json").read_text())
    if any(base[k] != summary["control"][k] for k in ("input", "source", "binary", "instrument", "lean")):
        raise ValueError("Reuse requires the same control")
    found = {}
    for row in summary["results"]:
        if "error" in row:
            continue
        if not row["id"].isdecimal():
            raise ValueError("Invalid trial id")
        file = path / row["id"] / "trace.json"
        prior = json.loads(file.read_text())
        trace["validate"](prior)
        trace["compare"](base, prior)
        if not prior["settings"] and "patch" in prior:
            found[prior["patch"]] = file.resolve()
            found[("source", prior["source"])] = file.resolve()
    return found


def apply_group(staged, work, patches, log=None):
    """Keep the member boundaries so a malformed diff can't become another's trailer."""
    digest = hashlib.sha256()
    members = []
    with (work / "idea.diff").open("xb") as out:
        for path in patches:
            raw = path.read_bytes()
            out.write(raw)
            digest.update(raw)
            members.append(dict(name=path.name, size=len(raw), sha256=hashlib.sha256(raw).hexdigest()))
    (work / "members.json").write_text(json.dumps(members, indent=2))
    source = trace["fingerprint"](staged)
    with (work / "idea.diff").open("rb") as stream:
        for member in members:
            print("Applying", member["name"], file=log, flush=True)
            subprocess.run(["git", "apply", "--no-index", "-"], cwd=staged,
                           input=stream.read(member["size"]), stderr=log, check=True)
            changed = trace["fingerprint"](staged)
            if changed == source:
                raise ValueError(f"No changes from {member['name']}")
            source = changed
    return source, digest.hexdigest()


def trial(session, work, options, patch, source, revision, cache, row, cache_only=False):
    baseline = json.loads((session / "control.json").read_text())
    data = {k: baseline[k] for k in ("input", "lean", "instrument", "source", "revision", "binary", "root")}
    data["settings"] = options
    binary = session / "frozen"
    if patch:
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            staged = Path(tmp) / "source"
            shutil.copytree(source, staged)
            data["source"], data["patch"] = apply_group(staged, work, patch)
            data["revision"] = revision + "+patch"
            if data["source"] == baseline["source"]:
                raise ValueError("Patch did not change the source")
            prior = cache.get(data["patch"])
            exact_patch = prior is not None
            if not exact_patch:
                prior = cache.get(("source", data["source"]))
            if prior:
                cached = json.loads(prior.read_text())
                if (cached["source"] != data["source"] or cached["settings"]
                        or (exact_patch and cached["patch"] != data["patch"])):
                    raise ValueError("Cached trial does not match applied source")
                trace["validate"](cached)
                data = dict(cached, patch=data["patch"], revision=data["revision"])
                row["reused"] = str(prior)
                print("Reused saved trace", prior)
            elif cache_only:
                raise LookupError(f"No saved trace for source {data['source']}")
            else:
                binary = trace["build_trace"](staged, data["lean"], Path(tmp) / "cache")
                data["binary"] = trace["fingerprint"](binary)
                raw = trace["execute"](binary, session / "sample.ndjson", {})
    else:
        if cache_only:
            raise LookupError("Runtime settings require a fresh trace")
        if "DIRECT_UNFOLD" in options and not baseline["direct_unfold"]:
            raise ValueError("Control does not support DIRECT_UNFOLD")
        raw = trace["execute"](binary, session / "sample.ndjson", options)
    if "reused" not in row:
        data.update(trace["parse"](raw))
    trace["compare"](baseline, data)
    (work / "trace.json").write_text(json.dumps(data))
    trace["report"](data, baseline, 8)
    before = totals(baseline)
    return {key: value - before[key] for key, value in totals(data).items()}


def prepare(session, work, options, patch, source):
    """Freeze inputs for the instruction meter without creating diagnostic evidence."""
    base = json.loads((session / "control.json").read_text())
    data = {k: base[k] for k in (*IDENTITY, "source")}
    data["settings"] = options
    if patch:
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            staged = shutil.copytree(source, Path(tmp) / "source")
            data["source"], data["patch"] = apply_group(staged, work, patch)
            if data["source"] == base["source"]:
                raise ValueError("Patch did not change the source")
    (work / "source.json").write_text(json.dumps(data))


def worker(session, work, options, patch, source, revision, cache, cache_only=False, prepare_only=False):
    # Each worker is a process. Capture native stderr, including compiler
    # and checker diagnostics, without mixing output from sibling trials.
    start = time.monotonic()
    work.mkdir()
    label = " + ".join(p.name for p in patch) if patch else " + ".join(f"{k}={v}" for k, v in options.items())
    row = dict(id=work.name, label=label)
    with (work / "log").open("x") as log, redirect_stdout(log):
        saved = os.dup(2)
        try:
            os.dup2(log.fileno(), 2)
            if prepare_only:
                prepare(session, work, options, patch, source)
            else:
                row["delta"] = trial(session, work, options, patch, source, revision, cache, row, cache_only)
        except Exception as error:
            traceback.print_exc(file=log)
            row["error"] = type(error).__name__
        finally:
            os.dup2(saved, 2)
            os.close(saved)
    row["seconds"] = round(time.monotonic() - start, 3)
    return row


def add_group(ideas, group, ablate, runtime=False):
    if len(set(group)) != len(group):
        raise ValueError("Duplicate bundle member")
    full = f"{len(ideas) + 1:03}"

    def add(members, metadata):
        options, patch = (runtime_group(members), None) if runtime else ({}, members)
        ideas.append((options, patch, metadata))

    add(group, {})
    if ablate and len(group) > 1:
        for i, member in enumerate(group):
            add(group[:i] + group[i + 1:], dict(full=full, omitted=member if runtime else member.name))


def compare_groups(results):
    by_id = {r["id"]: r for r in results}
    for r in results:
        if r.get("full") in by_id and "delta" in r:
            full = by_id[r["full"]]
            if "delta" in full:
                r["vs_full"] = {k: n - full["delta"][k] for k, n in r["delta"].items()}


def scores(reports):
    """Match runs by applied source and settings. Never pool overlapping prefixes."""
    reference = reports[0]
    records = {}
    for index, report in enumerate(reports):
        if (report["version"] != reference["version"] or
                report["control"]["source"] != reference["control"]["source"]):
            raise ValueError("Different Valgrind version or control source")
        control, = [r for r in report["results"] if r["id"] == "control"]
        if ("error" in control or control["source"] != report["control"]["source"]
                or control["settings"] or control["instructions"] <= 0):
            raise ValueError("Invalid measurement control")
        for row in report["results"]:
            if row is control or "error" in row:
                continue
            key = (row["source"], tuple(sorted(row["settings"].items())))
            item = records.setdefault(key, dict(label=row["label"], source=row["source"], samples={}))
            if index in item["samples"] or row["instructions"] <= 0:
                raise ValueError("Invalid or duplicate measurement for this source and settings")
            pct = 100 * (row["instructions"] / control["instructions"] - 1)
            item["samples"][index] = (pct, row["fuel"] < control["fuel"] and pct > 0)
    for item in records.values():
        observed = [v[0] for v in item["samples"].values()]
        distinct = {reports[i]["control"]["input"] for i in item["samples"]}
        if min(observed) < 0 < max(observed):
            item["status"] = "mixed"
        elif len(observed) < len(reports):
            item["status"] = "incomplete"
        elif max(observed) >= 0:
            item["status"] = "no clear cut"
        elif len(distinct) < 2:
            item["status"] = "one input"
        else:
            item["status"] = "lower on all"
    return sorted(records.values(), key=lambda x: (
        -len(x["samples"]), max(v[0] for v in x["samples"].values()), x["label"]))


def score(args):
    reports = [json.loads((p / "summary.json").read_text()) for p in args.measurements]
    rows = scores(reports)
    for i, report in enumerate(reports, 1):
        reused = [r["id"] for r in report["results"] if "reused" in r]
        if reused:
            print(f"S{i} screen only · reused counts for {', '.join(reused)}")
        for r in report["results"]:
            if "error" in r:
                print(f"S{i} {r['id']} FAILED {r['label']}")
        c = report["control"]
        print(f"S{i}  Lean {c['lean']}  input {c['input'][:12]}  {args.measurements[i-1]}")
    print("Guest instructions · complete comparisons first, then smallest worst increase")
    print("! = less fuel but more instructions    — = missing or failed")
    print("".join(f"{'S' + str(i+1):>11}" for i in range(len(reports))) + "    evidence      source      trial")
    for r in rows:
        cells = []
        for i in range(len(reports)):
            if i in r["samples"]:
                pct, mismatch = r["samples"][i]
                cells.append(f"{pct:+9.3f}%{'!' if mismatch else ' '}")
            else:
                cells.append("          —")
        print("".join(cells), f"   {r['status']:<13} {r['source'][:10]}  {r['label']}")
    print("Each row measures the entire trial. Check verdicts and repeat small differences before accepting.")
    if args.json:
        with args.json.open("x") as output:
            json.dump(dict(controls=[r["control"] for r in reports], scores=rows), output, indent=2)
    return int(any("error" in r for report in reports for r in report["results"]))


def runtime_group(group):
    options = {}
    for raw in group:
        values = trace["settings"](raw)
        if len(values) != 1 or not values[0] or options.keys() & values[0].keys():
            raise ValueError("Use one value per distinct setting in --together")
        options.update(values[0])
    return options


def apply_base(source, path):
    """Apply one trusted patch to a private snapshot before processing its deltas."""
    raw = path.read_bytes()
    before = trace["fingerprint"](source)
    subprocess.run(["git", "apply", "--no-index", "-"], cwd=source, input=raw, check=True)
    after = trace["fingerprint"](source)
    if before == after:
        raise ValueError("Base patch made no change")
    return dict(path=str(path.resolve()), sha256=hashlib.sha256(raw).hexdigest(), source=after)


def trials(args):
    ideas = [(opt, None, {}) for raw in args.set for opt in trace["settings"](raw) if opt]
    for group in args.together:
        add_group(ideas, group, args.ablate, runtime=True)
    groups = [[path] for path in args.patch] + args.bundle
    if args.base_patch:
        if args.set or args.together:
            raise ValueError("--base-patch accepts source trials only")
        base = args.base_patch.resolve()
        add_group(ideas, (base,), False)
    for group in groups:
        paths = tuple(p.resolve() for p in group)
        if args.base_patch and base in paths:
            raise ValueError("Do not repeat the base patch in a trial")
        add_group(ideas, paths, args.ablate)
    if not ideas:
        raise ValueError("Specify --set, --together, --patch or --bundle")
    if args.base_patch:
        # Prefix after generating omissions so the shared change is never omitted.
        ideas[1:] = [(opt, (base, *paths), meta) for opt, paths, meta in ideas[1:]]
    return ideas


def batch(args):
    session = args.session.resolve()
    output = args.output.resolve()
    if output.is_relative_to(trace["ROOT"]) or output.is_relative_to(session):
        raise ValueError("Use a fresh output directory outside the checkout and session")
    if any(output.is_relative_to(p.resolve()) for p in args.reuse):
        raise ValueError("Use output outside prior trace directories")
    if args.cache_only and not args.reuse:
        raise ValueError("--cache-only needs --reuse")
    if args.prepare_only and args.reuse:
        raise ValueError("Use measurement reuse after --prepare-only")
    if any(k.startswith("DIESIS_") for k in os.environ):
        raise ValueError("Unset DIESIS_* overrides")
    ideas = trials(args)
    with (session / "lock").open() as lock, tempfile.TemporaryDirectory() as tmp:
        fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        base = control(session)
        cache = {}
        for path in args.reuse:
            for key, file in previous(path, base).items():
                cache.setdefault(key, file)
        source = Path(tmp)
        revision = args.revision or base["revision"]
        if any(patch for _, patch, _ in ideas):
            info = trace["snapshot"](source, None if revision == "worktree" else revision)
            if info["source"] != base["source"]:
                raise ValueError("Patch base differs from control. Supply the matching --revision")
            revision = info["revision"]
        output.mkdir(mode=0o700)
        results = []
        with futures.ProcessPoolExecutor(max_workers=min(args.jobs, len(ideas))) as pool:
            tasks = {pool.submit(worker, session, output / f"{i:03}", opt, patch, source, revision,
                                 cache, args.cache_only, args.prepare_only): meta
                     for i, (opt, patch, meta) in enumerate(ideas, 1)}
            with (output / "results.jsonl").open("x") as log:
                for future in futures.as_completed(tasks):
                    row = future.result()
                    row.update(tasks[future])
                    results.append(row)
                    print(json.dumps(row), file=log, flush=True)
                    status = "reused" if "reused" in row else row.get("error", "done")
                    print(row["id"], status, row["label"], flush=True)
    identity = {k: base[k] for k in ("input", "binary", "source", "lean", "instrument")}
    if args.prepare_only:
        summary = dict(format="diesis-sources-v1", control=identity, fuel=base["fuel"],
                       results=sorted(results, key=lambda r: r["id"]))
        (output / "summary.json").write_text(json.dumps(summary, indent=2))
        return int(any("error" in r for r in results))
    compare_groups(results)
    results.sort(key=lambda r: ("error" in r, r.get("delta", {}).get(args.rank, 0), r["id"]))
    summary = dict(control=identity, totals=totals(base), rank=args.rank, results=results)
    (output / "summary.json").write_text(json.dumps(summary, indent=2))
    print("Work deltas against the control · negative saves work · measure speed separately")
    print(" ID   traversals       calls     created        fuel    trial")
    for r in results:
        fields = "".join(f"{r['delta'][k]:+12,}" for k in ("traversals", "calls", "created", "fuel")) if "delta" in r else "  FAILED · see log"
        label = f"{r['full']} without {r['omitted']}" if "full" in r else r["label"]
        if "vs_full" in r:
            label += f" ({r['vs_full'][args.rank]:+,} {args.rank} vs full)"
        print(f"{r['id']} {fields}    {label}")
    return int(any("error" in r for r in results))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    another = commands.add_parser("sample", help="start a session on another export without building")
    another.add_argument("session", type=Path)
    another.add_argument("export", type=Path)
    another.add_argument("output", type=Path)
    another.add_argument("--prefix", type=trace["positive"], help="first N declarations")
    another.set_defaults(action=sample)
    run = commands.add_parser("run", help="run independent settings and trusted source patches")
    run.add_argument("session", type=Path)
    run.add_argument("output", type=Path)
    run.add_argument("--set", action="append", default=[], help="KEY=number[,number...]")
    run.add_argument("--patch", type=Path, action="append", default=[], help="one git diff against the control")
    run.add_argument("--base-patch", type=Path, help="trace this patch as 001 and keep it in every source trial")
    run.add_argument("--bundle", type=Path, nargs="+", action="append", default=[],
                     help="apply multiple compatible git diffs as one trial")
    run.add_argument("--together", nargs="+", action="append", default=[],
                     help="combine several runtime settings in one trial")
    run.add_argument("--ablate", action="store_true",
                     help="also run each bundle or settings group without each member in turn")
    run.add_argument("--revision", help="commit matching the frozen source for patches")
    run.add_argument("--prepare-only", action="store_true",
                     help="freeze inputs for measure-batch without building or tracing")
    run.add_argument("--reuse", type=Path, action="append", default=[],
                     help="search a trusted trace batch for matching patches (repeatable)")
    run.add_argument("--cache-only", action="store_true", help="report misses without building or running trials")
    run.add_argument("--jobs", type=trace["positive"], required=True, help="simultaneous trials")
    run.add_argument("--rank", choices=("traversals", "calls", "created", "fuel"), default="traversals")
    run.set_defaults(action=batch)
    rank = commands.add_parser("score", help="compare saved instruction measurements across samples")
    rank.add_argument("measurements", type=Path, nargs="+", help="measure-batch output directories")
    rank.add_argument("--json", type=Path, help="write a new comparison report")
    rank.set_defaults(action=score)
    view = commands.add_parser("focus", help="rank a saved batch by selected edges and show displaced work")
    view.add_argument("control", type=Path, help="session control.json or its edge index")
    view.add_argument("output", type=Path, help="completed batch directory")
    view.add_argument("--edge", action="append", required=True, help="repeat to group edges")
    view.add_argument("--metric", choices=trace["FIELDS"]["edge"], default="traversals")
    view.set_defaults(action=focus)
    compact = commands.add_parser("index", help="extract small edge counters for repeated estimates")
    compact.add_argument("report", type=Path)
    compact.add_argument("output", type=Path)
    compact.set_defaults(action=index)
    model = commands.add_parser("estimate", help="model one shortcut without executing the checker")
    model.add_argument("report", type=Path)
    model.add_argument("--edge", required=True, help="e.g. 'EvalNeutral>EvalRev'")
    model.add_argument("--metric", choices=trace["FIELDS"]["edge"], default="calls")
    rate = model.add_mutually_exclusive_group(required=True)
    rate.add_argument("--hit-rate", type=float, help="assumed percent of events avoided")
    rate.add_argument("--candidate", type=Path, help="derive event reduction from a matching trace or index")
    model.add_argument("--saved", type=float, required=True, help="instructions avoided per hit")
    model.add_argument("--cost", type=float, required=True, help="extra instructions on every event")
    model.add_argument("--instructions", type=trace["positive"], help="matching untraced instruction count")
    model.set_defaults(action=offline)
    args = parser.parse_args()
    return args.action(args)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Batch failed. {error}")
