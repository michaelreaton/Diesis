#!/usr/bin/env python3
"""Search combinations of trusted kernel patches or runtime settings and recheck the winner."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
from itertools import combinations
import json
import math
from pathlib import Path
import runpy
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
mine = runpy.run_path(str(HERE / "mine-batch.py"))
meter = mine["meter"]
batch = meter["batch"]
positive = meter["trace"]["positive"]


def design(items, depth, runtime):
    """Keep single losses in the search. Never try two values of the same knob together."""
    if len(set(items)) != len(items):
        raise ValueError("Duplicate candidate")
    for n in range(1, min(len(items), depth) + 1):
        for group in combinations(items, n):
            if runtime and len({k.partition("=")[0] for k in group}) != n:
                continue
            yield group


def omissions(items):
    """Run the complete patch and each file omission, using the reference for the empty set."""
    items = tuple(items)
    yield items
    if len(items) > 1:
        for i in range(len(items)):
            yield items[:i] + items[i+1:]


def diagnose(rows, groups, ref, files, failures, by_edit=False):
    full = next(iter(groups))
    variants = list(groups)[1:] or [ref]
    effects = []
    parts = files if by_edit else groups[full]
    for path, key in zip(parts, variants, strict=True):
        item = dict(file=files[Path(path).name]["file"], without=key)
        if full not in rows or key not in rows:
            item.update(status="unknown", failures={k: failures[k] for k in (full, key) if k in failures})
        else:
            a, b = rows[full], rows[key]
            saved = b["instructions"] - a["instructions"]
            item.update(status="helps" if saved > 0 else "hurts" if saved < 0 else "flat",
                        saved=saved, fuel_delta=a["fuel"] - b["fuel"],
                        reused="reused" in a or "reused" in b)
        effects.append(item)
    return {"full": full, "edits" if by_edit else "files": effects}


def export_winner(out, ranking, plan):
    """Export disjoint file patches or a standalone variant against the shared base."""
    if not ranking or ranking[0]["saved"] <= 0:
        return None
    winner = ranking[0]
    parts = []
    for path in winner["members"]:
        raw = Path(path).read_bytes()
        if hashlib.sha256(raw).hexdigest() != plan["patches"][path]:
            raise ValueError("Winning part changed during the campaign")
        parts.append(raw)
    raw = b"".join(parts)
    with (out / "best.diff").open("xb") as stream:
        stream.write(raw)
    return dict(id=winner["id"], source=winner["source"], sha256=hashlib.sha256(raw).hexdigest())


def confidence(samples, budget, margin):
    # A predeclared fixed-size two-sided sign test. Early exits only for
    # futility, never for apparent success. The search itself supplies no votes.
    if (not samples or len(samples) > budget or not math.isfinite(margin) or margin < 0
            or not all(map(math.isfinite, samples))):
        raise ValueError("Invalid sample, repeat budget or noise margin")
    wins = sum(x > margin for x in samples)
    losses = sum(x < -margin for x in samples)
    n = len(samples)
    median = statistics.median(samples)
    remaining = budget - n
    best = max(wins, losses) + remaining
    p = min(1, 2 * sum(math.comb(budget, i) for i in range(best, budget + 1)) / 2**budget)
    state = "continue"
    if remaining == 0:
        state = ("saving" if wins > losses else "regression") if p <= .05 else "inconclusive"
    elif budget >= 6 and p > .05:
        state = "futile"
    return dict(n=n, median_pct=median, mad_pct=statistics.median(abs(x-median) for x in samples),
                min_pct=min(samples), max_pct=max(samples), wins=wins, losses=losses,
                best_possible_p=p, status=state)


def checked(folder):
    report = mine["read"](folder / "summary.json")
    rows = {}
    seen = set()
    for row in report["results"]:
        key = row["id"]
        if key in seen or not (key == "control" or key.isdecimal()):
            raise ValueError("Invalid measurement id")
        seen.add(key)
        if "error" in row:
            continue
        path = folder / key
        for field, func in (("instructions", "count"), ("runner", "runner_hash"), ("probe", "probe_hash")):
            if row[field] != meter[func](path):
                raise ValueError(f"Changed {field} in {path}")
        # Recompute from the verified total, even for archives predating projections.
        row.pop("projection", None)
        if "control" in report and "version" in report:
            projection = meter["standings"](report["control"], report["version"], row["instructions"])
            if projection:
                row["projection"] = projection
        rows[key] = row
    return report, rows


def rank(rows, groups, ref):
    base = rows[ref]
    by_group = {group: rows[k] for k, group in groups.items() if k in rows}
    results = []
    for key, group in groups.items():
        if key not in rows:
            continue
        row = rows[key]
        saved = base["instructions"] - row["instructions"]
        result = dict(id=key, members=group, instructions=row["instructions"], saved=saved,
                      saved_pct=100 * saved / base["instructions"], fuel_delta=row["fuel"] - base["fuel"],
                      source=row["source"], settings=row["settings"], reused="reused" in row or "reused" in base)
        if "projection" in row:
            result["projection"] = row["projection"]
        if len(group) > 1:
            result["marginal"] = {item: by_group[rest]["instructions"] - row["instructions"]
                                  for i, item in enumerate(group)
                                  if (rest := group[:i] + group[i+1:]) in by_group}
            if all((x,) in by_group for x in group):
                singles = [base["instructions"] - by_group[(x,)]["instructions"] for x in group]
                result.update(extra=saved - sum(singles), beyond_best=saved - max(singles))
        results.append(result)
    return sorted(results, key=lambda x: (-x["saved"], x["id"]))


def comparison(row):
    p = row.get("projection")
    if not p:
        return "1.1.0 and first unavailable for this sample"
    return (f'{p["saved_vs_110_pct"]:+.3f}% saved vs 1.1.0 · '
            f'{p["estimated_mathlib"]/1e9:.2f}B projected · '
            f'{p["cut_to_first_pct"]:.3f}% left to cut for first'
            + (f' · #{p["rank_current"]} Dec 20 / #{p["rank_combined"]} with absent December entries'
               if "rank_combined" in p else ""))


def invoke(script, args, folder):
    with (folder.parent / (folder.name + ".log")).open("x") as log:
        cmd = [sys.executable, "-B", str(HERE / script), *map(str, args)]
        print(json.dumps(cmd), file=log, flush=True)
        result = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT)
    # Individual conflicts and cache misses are recoverable. A failed batch isn't.
    if result.returncode and not (folder / "summary.json").exists():
        raise ValueError(f"{script} failed, see {log.name}")
    return mine["read"](folder / "summary.json")


def validate(folder, control, expected):
    report, rows = checked(folder)
    if report["control"] != control or rows.keys() != expected.keys():
        raise ValueError("Missing or incompatible trial")
    for key, row in rows.items():
        spec = expected[key]
        if any(row[k] != spec[k] for k in ("source", "settings", "fuel")):
            raise ValueError(f"Wrong source, settings or fuel on {key}")
        meter["check_report"]((folder / key / "stdout").read_text(), spec)
    return rows


def transfer(folder, base, version, rows, groups, ref):
    """Compare only fresh, paired observations of the same builds on another input."""
    report, saved = checked(folder)
    index = meter["reuse_index"](report, base, version)
    for key, row in saved.items():
        expected = base if key == "control" else dict(counts=base["counts"], fuel=row["fuel"])
        if meter["check_report"]((folder / key / "stdout").read_text(), expected) != row["fuel"]:
            raise ValueError(f"Changed fuel in {folder / key}")
    matched, missing = {}, {}
    for key, row in rows.items():
        candidate = index.get(meter["identity"](row))
        if not candidate:
            missing[key] = "no matching source and settings"
        elif "reused" in candidate:
            missing[key] = "reused count"
        elif any(row[k] != candidate[k] for k in ("runner", "binary", "probe")):
            missing[key] = "different build or probe"
        else:
            matched[key] = candidate
    result = dict(archive=str(folder), input=base["input"], missing=missing, ranking=[])
    if ref not in matched:
        return result
    result["reference"] = matched[ref]
    screen = {r["id"]: r["saved_pct"] for r in rank(rows, groups, ref)}
    for trial in rank(matched, groups, ref):
        key = trial["id"]
        trial.update(archive_id=matched[key]["id"], screen_pct=screen[key],
                     shift_pp=trial["saved_pct"] - screen[key], reversed=trial["saved_pct"] * screen[key] < 0)
        result["ranking"].append(trial)
    return result


def campaign(args):
    session, out = args.session.resolve(), args.output.resolve()
    protected = [session, meter["trace"]["ROOT"], *(p.resolve() for pair in args.reuse for p in pair)]
    protected.extend(p.resolve() for p in args.measure_cache)
    protected.extend(p.resolve() for pair in args.transfer_cache for p in pair)
    if any(out.is_relative_to(p) for p in protected):
        raise ValueError("Use fresh output outside the checkout and session")
    if args.cache_only and (args.repeat or args.preflight or not (args.reuse or args.measure_cache)
                            or (not args.direct and (args.setting or not args.reuse))):
        raise ValueError("Cache-only needs compatible archives and no execution")
    if args.setting and args.base_patch:
        raise ValueError("Runtime settings require the frozen control")
    if not math.isfinite(args.margin) or args.margin < 0:
        raise ValueError("Use a nonnegative noise margin")
    if args.by_edit and not args.diagnose:
        raise ValueError("--by-edit requires --diagnose")
    if args.diagnose:
        if args.depth:
            raise ValueError("--diagnose already selects the whole patch and every file omission")
        out.mkdir(mode=0o700)
        split = out / "split"
        revision = mine["read"](session / "control.json")["revision"]
        combine = runpy.run_path(str(HERE / "combine-batch.py"))["combine"]
        split_plan = combine(split, [args.diagnose], None if revision == "worktree" else revision,
                             base_patch=args.base_patch, by_edit=args.by_edit)
        if args.by_edit:
            args.patch = [split / "combined.diff"] + [
                split / "edits" / name for name, item in split_plan["edits"].items() if item["sha256"]]
        else:
            args.patch = [split / "parts" / name for name in split_plan["parts"]]
    elif not args.depth:
        raise ValueError("Specify --depth for a combination search")
    items = args.setting or [str(p.resolve()) for p in args.patch]
    if args.setting:
        normalized = []
        for item in items:
            setting = batch["runtime_group"]([item])
            if "DIRECT_UNFOLD" in setting:
                raise ValueError("DIRECT_UNFOLD is diagnostic only")
            (name, value), = setting.items()
            normalized.append(f"{name}={value}")
        items = normalized
    ref = "001" if args.base_patch else "control"
    if args.by_edit:
        variants = [(p,) for p in items]
    else:
        variants = omissions(items) if args.diagnose else design(items, args.depth, bool(args.setting))
    groups = {f"{i:03}": g for i, g in enumerate(variants, 2 if args.base_patch else 1)}
    plan = dict(reference=ref, groups=groups, repeats=args.repeat, margin_pct=args.margin, jobs=args.jobs,
                patches={str(p.resolve()): hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in (args.patch or []) + ([args.base_patch] if args.base_patch else [])})
    if args.diagnose:
        if args.base_patch and plan["patches"][str(args.base_patch.resolve())] != split_plan["base_patch"]["sha256"]:
            raise ValueError("Shared base changed while splitting")
        pieces = split_plan["edits" if args.by_edit else "parts"]
        expected = {k: v["sha256"] for k, v in pieces.items()}
        if args.by_edit:
            expected["combined.diff"] = split_plan["sha256"]
        if any(plan["patches"][p] != expected[Path(p).name] for p in items):
            raise ValueError("Split file changed")
    else:
        out.mkdir(mode=0o700)
    (out / "plan.json").write_text(json.dumps(plan, indent=2))
    print(f"{len(groups)} combinations · reference {ref}", flush=True)
    if args.plan:
        return 0
    t, m = out / ("sources" if args.direct else "trace"), out / "measure"
    shared = ["--jobs", args.jobs] + (["--cache-only"] if args.cache_only else [])
    vg = ["--valgrind", args.valgrind, "--include", args.include]
    trace_args = ["run", session, t, *(["--jobs", args.jobs, "--prepare-only"] if args.direct else shared)]
    measure_args = [session, t, m, *shared, *vg]
    if args.preflight:
        measure_args.append("--preflight")
    if args.base_patch:
        trace_args.extend(["--base-patch", args.base_patch])
    for group in groups.values():
        trace_args.extend(["--together" if args.setting else "--bundle", *group])
    for old_t, old_m in args.reuse:
        if not args.direct:
            trace_args.extend(["--reuse", old_t])
        measure_args.extend(["--reuse", old_m])
    for path in args.measure_cache:
        measure_args.extend(["--reuse", path])
    traces = invoke("trace-batch.py", trace_args, t)
    result = dict(failures={}, ranking=[], repeats=[], control=traces["control"], direct=args.direct)

    def save():
        path = out / "result.tmp"
        path.write_text(json.dumps(result, indent=2))
        path.replace(out / "result.json")

    control = batch["control"](session)
    valid = {"control": control}
    for row in traces["results"]:
        key = row["id"]
        if "error" in row:
            result["failures"][key] = dict(stage=t.name, error=row["error"], log=str(t/key/"log"))
        else:
            data = meter["trial_input"](t / key, args.direct)
            meter["trace"]["compare"](control, data)
            # Drop the large shape tables as soon as each trial is checked.
            valid[key] = {k: data[k] for k in ("source", "settings", "fuel", "counts") if k in data}
            if args.setting:
                if batch["runtime_group"](groups[key]) != valid[key]["settings"]:
                    raise ValueError("Changed runtime setting")
            else:
                members = mine["read"](t / key / "members.json")
                paths = ([str(args.base_patch.resolve())] if args.base_patch else []) + list(groups.get(key, ()))
                if [x["sha256"] for x in members] != [plan["patches"][p] for p in paths]:
                    raise ValueError("A candidate changed during the campaign")
    save()
    if ref not in valid or not (groups.keys() & valid.keys()):
        print("No comparable trials. See", out / "result.json")
        return 1
    report = invoke("measure-batch.py", measure_args, m)
    for row in report["results"]:
        key = row["id"]
        if "error" in row:
            result["failures"][key] = dict(stage="measure", error=row.get("first_failure", row["error"]),
                                           log=str(m/key/"log"))
            del valid[key]
        elif args.direct and key != "control":
            # validate() checks the measured fuel against both raw passes, then
            # confirmations must reproduce it exactly.
            valid[key]["fuel"] = row["fuel"]
    save()
    rows = validate(m, traces["control"], valid)
    result["version"] = report["version"]
    if ref not in rows or "control" not in rows:
        return 1
    result["reference"] = rows[ref]
    result["ranking"] = rank(rows, groups, ref)
    if args.diagnose:
        full = next(iter(groups))
        if full in rows and rows[full]["source"] != split_plan["source"]:
            raise ValueError("Whole trial differs from the supplied patch")
        result["diagnosis"] = diagnose(rows, groups, ref, pieces, result["failures"], args.by_edit)
        result["best_patch"] = export_winner(out, result["ranking"], plan)
        for effect in result["diagnosis"]["edits" if args.by_edit else "files"]:
            print(effect["status"], effect["file"], "· instructions saved by including change",
                  effect.get("saved", "unknown"), "· omitted in", effect["without"],
                  "[screen]" if effect.get("reused") else "")
    save()
    print(ref, comparison(rows[ref]), "· reference", flush=True)
    for r in result["ranking"]:
        print(r["id"], comparison(r), f'· {r["saved_pct"]:+.4f}% saved vs {ref}',
              *[Path(x).name for x in r["members"]], flush=True)
    print(len(result["failures"]), "failed or missing", flush=True)
    if args.transfer_cache:
        result["transfers"] = []
        for session2, folder in args.transfer_cache:
            with (session2 / "lock").open() as lock:
                fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
                target = batch["control"](session2.resolve())
            if target["input"] == control["input"] or any(target[k] != control[k]
                                                         for k in ("source", "instrument", "lean")):
                raise ValueError("Transfer requires a different input on the same frozen source and profile")
            audit = transfer(folder.resolve(), target, report["version"], rows, groups, ref)
            result["transfers"].append(audit)
            save()
            print("Transfer", folder, "· unmatched", audit["missing"])
            if "reference" in audit:
                print(ref, comparison(audit["reference"]), "· reference")
            for r in audit["ranking"]:
                print(r["id"], comparison(r), f'· {r["saved_pct"]:+.4f}% saved vs {ref}',
                      f'· shift {r["shift_pp"]:+.4f} pp', "REVERSED" if r["reversed"] else "")
    if result["ranking"] and result["ranking"][0]["saved"] > 0 and args.repeat:
        winner = result["ranking"][0]["id"]
        keys = {"control", ref, winner}
        ids = sorted(keys - {"control"})
        # Bound simultaneous checkers across all confirmation pairs by --jobs.
        width = min(args.repeat, max(1, args.jobs // len(keys)))

        def replay(i):
            dest = out / f"repeat-{i}"
            invoke("measure-batch.py", [session, m, dest, "--replay", "--jobs", min(args.jobs, len(keys)),
                                        *vg, "--ids", *ids], dest)
            fresh = validate(dest, report["control"], {k: valid[k] for k in keys})
            for k in keys:
                if "reused" in fresh[k] or any(fresh[k][f] != rows[k][f] for f in ("runner", "probe")):
                    raise ValueError("Reused or changed binary in confirmation")
            trial = rank(fresh, {winner: groups[winner]}, ref)[0]
            return dict(reference=fresh[ref]["instructions"], **trial)

        with ThreadPoolExecutor(max_workers=width) as pool:
            for i in range(1, args.repeat + 1, width):
                wave = range(i, min(i + width, args.repeat + 1))
                pending = [(j, pool.submit(replay, j)) for j in wave]
                for index, future in pending:
                    try:
                        trial = future.result()
                        result["repeats"].append(trial)
                        print(f"Repeat {index}", comparison(trial), flush=True)
                    except (OSError, KeyError, ValueError) as exc:
                        result["failures"][f"repeat-{index}"] = dict(stage="confirmation", error=str(exc))
                        result.pop("confidence", None)
                        save()
                        raise
                samples = [x["saved_pct"] for x in result["repeats"]]
                result["confidence"] = confidence(samples, args.repeat, args.margin)
                save()
                print(result["confidence"], flush=True)
                if result["confidence"]["status"] == "futile":
                    break
    return int(bool(result["failures"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("session", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--base-patch", type=Path)
    ideas = parser.add_mutually_exclusive_group(required=True)
    ideas.add_argument("--patch", type=Path, nargs="+")
    ideas.add_argument("--setting", nargs="+")
    ideas.add_argument("--diagnose", type=Path, help="measure a diff and each file omission, export the best saving")
    parser.add_argument("--by-edit", action="store_true", help="with --diagnose, omit individual edits within files")
    parser.add_argument("--depth", type=positive, help="maximum combination size (except --diagnose)")
    parser.add_argument("--jobs", type=positive, required=True)
    parser.add_argument("--reuse", type=Path, nargs=2, action="append", default=[], metavar=("TRACE", "MEASURE"))
    parser.add_argument("--direct", action="store_true", help="skip the diagnostic build and trace pass")
    parser.add_argument("--measure-cache", type=Path, action="append", default=[],
                        help="reuse trusted measurements without requiring matching trace archives")
    parser.add_argument("--preflight", action="store_true", help="check new builds before Cachegrind")
    parser.add_argument("--transfer-cache", type=Path, nargs=2, action="append", default=[],
                        metavar=("SESSION", "MEASURE"), help="audit fresh pairs from another sample offline")
    parser.add_argument("--repeat", type=positive, default=0, help="fresh pairs for the screen winner")
    parser.add_argument("--margin", type=float, default=0, help="minimum effect in percentage points")
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--include", type=Path, default=Path("/usr/include"))
    parser.add_argument("--cache-only", action="store_true")
    parser.add_argument("--plan", action="store_true")
    return campaign(parser.parse_args())


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(f"Campaign failed. {exc}")
