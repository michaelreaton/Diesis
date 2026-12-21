#!/usr/bin/env python3
"""Find useful changes in losing batches and assemble a new trial offline."""

import argparse
from collections import defaultdict
from functools import cache
import hashlib
from itertools import combinations
import json
from pathlib import Path
import runpy
import shlex
import shutil
import subprocess
import sys
import tempfile

meter = runpy.run_path(str(Path(__file__).with_name("measure-batch.py")))
trace = meter["trace"]


def read(path):
    return json.loads(path.read_text())


def candidates(root):
    """List possible trace batches for each measurement, without picking among ties."""
    if not root.is_dir():
        raise ValueError(f"Missing archive {root}")
    traces, measurements = [], []
    for path in sorted(root.rglob("summary.json")):
        summary = read(path)
        if not isinstance(summary, dict) or not {"control", "results"} <= summary.keys():
            continue
        if "totals" in summary or summary.get("format") == "diesis-sources-v1":
            traces.append((path.parent, summary))
        elif "version" in summary:
            measurements.append((path.parent, summary))
    if not measurements:
        raise ValueError(f"No measurements under {root}")
    # A trace can span several MB. Keep only the small identity for this scan.
    @cache
    def identity(path):
        return meter["identity"](read(path))

    for counts, report in measurements:
        replay = report.get("replay")
        origin = replay.get("original") if replay else report["control"]
        trials = [r for r in report["results"] if r["id"] != "control" and "error" not in r]
        if any(not r["id"].isdecimal() for r in trials):
            raise ValueError(f"No usable trial set in {counts}")
        if not trials or origin is None:
            yield counts, report, []
            continue
        matches = []
        for folder, batch in traces:
            if batch["control"] != origin:
                continue
            valid = {r["id"] for r in batch["results"] if "error" not in r}
            manifest = "source.json" if batch.get("format") == "diesis-sources-v1" else "trace.json"
            if all(r["id"] in valid and identity(folder / r["id"] / manifest)
                   == meter["identity"](r) for r in trials):
                matches.append(folder)
        yield counts, report, matches


def discover(root):
    """Pair trusted archives by control and trial identity, independent of folder names."""
    pairs = []
    for counts, report, matches in candidates(root):
        if not any(r["id"] != "control" and "error" not in r for r in report["results"]):
            raise ValueError(f"No usable trial set in {counts}")
        if len(matches) != 1:
            raise ValueError(f"Found {len(matches)} matching trace batches for {counts}. "
                             "Use --pair with the original traces.")
        pairs.append((matches[0], counts))
    return pairs


def inventory(root):
    """Index a mixed archive for subsequent verification in separate mining runs."""
    groups = defaultdict(list)
    unresolved = []
    for counts, report, matches in candidates(root):
        if len(matches) != 1:
            unresolved.append(dict(counts=str(counts), matches=list(map(str, matches))))
            continue
        control = report["control"]
        key = (control["source"], control["lean"], control["input"], report["version"])
        groups[key].append([str(matches[0]), str(counts)])
    return dict(groups=[dict(source=s, lean=l, input=i, version=v, pairs=p)
                        for (s, l, i, v), p in groups.items()], unresolved=unresolved)


class Snapshots:
    """Keep one copy of each distinct file while the verified trees are available."""

    def __init__(self):
        self.trees = {}
        self.blobs = {}

    def capture(self, key, root):
        if key in self.trees:
            return
        tree = {}
        for file in root.rglob("*"):
            if file.is_symlink():
                raise ValueError("Cannot isolate symlink changes")
            if file.is_file():
                raw = file.read_bytes()
                digest = hashlib.sha256(raw).digest()
                self.blobs.setdefault(digest, raw)
                tree[file.relative_to(root)] = digest
        self.trees[key] = tree

    def difference(self, left, right):
        a, b = self.trees[left], self.trees[right]
        changed = (p for p in a.keys() | b.keys() if a.get(p) != b.get(p))
        first = next(changed, None)
        return first if next(changed, None) is None else None

    def delta(self, left, right, name):
        """Emit just the differing file, including creation, deletion and missing final newlines."""
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for sub, key in (("a", left), ("b", right)):
                (work / sub).mkdir()
                if name in self.trees[key]:
                    path = work / sub / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(self.blobs[self.trees[key][name]])
            diff = subprocess.run(["git", "diff", "--no-index", "--no-prefix", "--no-color",
                                   "--no-ext-diff", "--no-textconv", "--binary", "--", "a", "b"],
                                  cwd=work, stdout=subprocess.PIPE)
            if diff.returncode != 1:
                raise ValueError(f"Cannot extract change in {name}")
            subprocess.run(["git", "apply", "--no-index", "-"], cwd=work / "a", input=diff.stdout, check=True)
            if trace["fingerprint"](work / "a") != trace["fingerprint"](work / "b"):
                raise ValueError(f"Cannot reproduce change in {name}")
            return diff.stdout


def isolate(snapshots, batches, inputs, dest):
    """Recover one-file contrasts even when both candidates were monolithic patches."""
    pairs = []
    directions = defaultdict(set)
    folder = dest / "isolated"
    folder.mkdir()
    for label, rows in batches.items():
        for a, b in combinations(rows.values(), 2):
            if a["source"] == b["source"] or a["instructions"] == b["instructions"]:
                continue
            slow, fast = sorted((a, b), key=lambda r: -r["instructions"])
            left, right = slow["source"], fast["source"]
            name = snapshots.difference(left, right)
            if name is None:
                continue
            path = folder / f"{label}-{slow['id']}-to-{fast['id']}.diff"
            raw = snapshots.delta(left, right, name)
            path.write_bytes(raw)
            directions[frozenset((left, right))].add(right)
            pairs.append(dict(batch=label, before=slow["id"], after=fast["id"], file=str(name),
                              start=left, end=right, saved=slow["instructions"] - fast["instructions"],
                              reused=any(r["id"] in inputs[label]["reused"] for r in (slow, fast)),
                              patch=str(path.relative_to(dest)), sha256=hashlib.sha256(raw).hexdigest()))
    for p in pairs:
        p["mixed"] = len(directions[frozenset((p["start"], p["end"]))]) > 1
    return sorted(pairs, key=lambda r: (r["batch"], -r["saved"]))


def collect(traces, counts, source, patches, report, snapshots=None):
    """Check the raw evidence and recover patch identities independently of labels."""
    batch = read(traces / "summary.json")
    replay = report.get("replay")
    origin = replay["original"] if replay else report["control"]
    identity = ("lean", "source", "instrument")
    if batch["control"] != origin or any(origin[k] != report["control"][k] for k in identity):
        raise ValueError("Trace and measurement controls differ")
    valid = {r["id"] for r in batch["results"] if "error" not in r}
    ids = [r["id"] for r in report["results"]]
    if len(ids) != len(set(ids)):
        raise ValueError("Duplicate trial id")
    first = next((r["id"] for r in report["results"] if r["id"].isdecimal()
                  and r["id"] in valid and "error" not in r), None)
    if first is None:
        raise ValueError("No successful trials")
    prepared = batch.get("format") == "diesis-sources-v1"
    original_counts = read(traces / first / ("source.json" if prepared else "trace.json"))["counts"]
    expected = replay["counts"] if replay else original_counts
    if expected[2:] != [0, 0] or original_counts[2:] != [0, 0]:
        raise ValueError("Failed or declined checks")
    rows = {}
    failed = []
    for row in report["results"]:
        key = row["id"]
        if key != "control" and (not key.isdecimal() or key not in valid):
            raise ValueError(f"Invalid trial id {key}")
        if "error" in row:
            failed.append(key)
            continue
        folder = counts / key
        if row["instructions"] != meter["count"](folder):
            raise ValueError(f"Changed count for {key}")
        if "runner" in row and meter["runner_hash"](folder) != row["runner"]:
            raise ValueError(f"Changed binary for {key}")
        if "probe" in row and meter["probe_hash"](folder) != row["probe"]:
            raise ValueError(f"Changed probe for {key}")
        meter["check_report"]((folder / "stdout").read_text(), dict(counts=expected, fuel=row["fuel"]))
        if row["settings"]:
            if key == "control":
                raise ValueError("Control has overrides")
            continue
        members = []
        if key == "control":
            fuel = replay["fuel"] if replay else (batch if prepared else batch["totals"])["fuel"]
            if row["source"] != batch["control"]["source"] or row["fuel"] != fuel:
                raise ValueError("Wrong control source or fuel")
            if snapshots is not None:
                snapshots.capture(row["source"], source)
        else:
            trial = traces / key
            data = meter["trial_input"](trial, prepared)
            for field in ("instrument", "input", "lean"):
                if data[field] != batch["control"][field]:
                    raise ValueError(f"Mismatched {field} on {key}")
            if data["counts"] != original_counts or any(data[f] != row[f] for f in ("settings", "source")):
                raise ValueError(f"Trial {key} does not match measurement")
            if not prepared and origin["input"] == report["control"]["input"] and data["fuel"] != row["fuel"]:
                raise ValueError(f"Trial {key} does not match measurement")
            with tempfile.TemporaryDirectory() as tmp:
                work = Path(tmp)
                with (work / "log").open("w") as log:
                    staged = meter["stage_trial"](trial, data, source, work, log)
                if snapshots is not None:
                    snapshots.capture(row["source"], staged)
                for i, member in enumerate(read(trial / "members.json")):
                    digest = member["sha256"]
                    patches[digest] = (member["name"], (work / f"{i}.patch").read_bytes())
                    members.append(digest)
        rows[key] = dict(id=key, members=tuple(members), source=row["source"], instructions=row["instructions"])
    if "control" not in rows:
        raise ValueError("No measured control")
    return rows, failed


def relative_to(rows, base):
    """Use a measured, standalone base in this same run. Keep its original id."""
    prefix = (base["sha256"],)
    refs = [r for r in rows.values() if r["members"] == prefix]
    if len(refs) != 1 or refs[0]["source"] != base["source"]:
        raise ValueError("Expected one matching standalone base measurement per batch")
    result = {"control": dict(refs[0], members=())}
    for key, row in rows.items():
        if key == "control" or row is refs[0]:
            continue
        if row["members"][:1] != prefix or prefix[0] in row["members"][1:]:
            raise ValueError(f"Trial {key} must start with the base patch exactly once")
        result[key] = dict(row, members=row["members"][1:])
    return result


def interactions(batches):
    """Compare a measured pair with both single changes on the same input."""
    for label, rows in batches.items():
        singles = defaultdict(list)
        for row in rows.values():
            if len(row["members"]) == 1:
                singles[row["members"][0]].append(row)
        for row in rows.values():
            if len(row["members"]) != 2:
                continue
            a, b = row["members"]
            if a == b or len(singles[a]) != 1 or len(singles[b]) != 1:
                continue
            left, right = singles[a][0], singles[b][0]
            n = row["instructions"]
            saved = rows["control"]["instructions"] - n
            yield dict(batch=label, trial=row["id"], left=left["id"], right=right["id"],
                       saved=saved, beyond_best=min(left["instructions"], right["instructions"]) - n,
                       extra=saved - (2 * rows["control"]["instructions"]
                                      - left["instructions"] - right["instructions"]))


def evidence(batches):
    """Only compare members within one measurement run, preserving patch order."""
    effects = defaultdict(list)
    bundles = defaultdict(list)
    for label, rows in batches.items():
        control = rows["control"]["instructions"]
        groups = defaultdict(list)
        for row in rows.values():
            groups[row["members"]].append(row)
        for row in rows.values():
            members = row["members"]
            if not members:
                continue
            n = row["instructions"]
            bundles[members].append(dict(batch=label, trial=row["id"], change=(n - control) / control))
            for i, member in enumerate(members):
                for other in groups[members[:i] + members[i+1:]]:
                    diff = n - other["instructions"]
                    effects[member].append(dict(batch=label, trial=row["id"], without=other["id"],
                                                delta=diff, change=diff / control, losing=n > control))
    return effects, bundles


def propose(source, patches, effects, bundles, dest):
    """Greedy test proposal. Evidence on a group never proves its subsets."""
    ranked = []
    blocked = set()
    for member, samples in effects.items():
        worst = max(s["change"] for s in samples)
        if worst < 0:
            ranked.append((worst, (member,), "paired"))
        else:
            blocked.add(member)
    for group, samples in bundles.items():
        worst = max(s["change"] for s in samples)
        if worst < 0:
            ranked.append((worst, group, "bundle"))
    decisions = {}
    selected = []
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp) / "source"
        shutil.copytree(source, stage)
        for _, group, reason in sorted(ranked, key=lambda r: (r[0], len(r[1]), r[1])):
            for member in group:
                if member in decisions:
                    continue
                if member in blocked:
                    decisions[member] = "inconsistent or non-improving comparisons"
                    continue
                raw = patches[member][1]
                result = subprocess.run(["git", "apply", "--no-index", "-"], cwd=stage, input=raw,
                                        stderr=subprocess.PIPE)
                if result.returncode:
                    decisions[member] = "conflict or dependency"
                    continue
                selected.append(member)
                decisions[member] = reason
        fingerprint = trace["fingerprint"](stage)
    for i, member in enumerate(selected, 1):
        (dest / f"{i:0{len(str(len(selected)))}}-{member[:12]}.diff").write_bytes(patches[member][1])
    return selected, decisions, fingerprint


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pair", action="append", nargs=2, type=Path, default=[], metavar=("TRACES", "COUNTS"))
    parser.add_argument("--discover", action="append", type=Path, default=[], metavar="ARCHIVE",
                        help="match measurements to traces under a trusted local directory")
    parser.add_argument("--revision", help="source revision used for these batches, defaults to working tree")
    parser.add_argument("--base-patch", type=Path, help="compare deltas against this measured common patch")
    parser.add_argument("--isolate", action="store_true", help="extract measured one-file differences")
    parser.add_argument("--inventory", type=Path, metavar="ARCHIVE",
                        help="only group candidate pairs by source, Lean, input and Valgrind version")
    args = parser.parse_args()
    if args.inventory:
        if args.pair or args.discover or args.revision or args.base_patch or args.isolate:
            parser.error("--inventory takes only an output directory and an archive")
        dest = args.output.resolve()
        if dest.is_relative_to(trace["ROOT"]) or dest.is_relative_to(args.inventory.resolve()):
            parser.error("Use fresh output outside the checkout and archive")
        index = inventory(args.inventory.resolve())
        dest.mkdir(mode=0o700)
        (dest / "inventory.json").write_text(json.dumps(index, indent=2))
        print(sum(len(g["pairs"]) for g in index["groups"]), "candidate pairs in",
              len(index["groups"]), "groups,", len(index["unresolved"]), "unresolved")
        return
    for root in args.discover:
        args.pair.extend(discover(root))
    if not args.pair:
        parser.error("Specify --pair or --discover")
    if len({counts.resolve() for _, counts in args.pair}) != len(args.pair):
        parser.error("Duplicate measurement directory")
    dest = args.output.resolve()
    if dest.is_relative_to(trace["ROOT"]) or any(dest.is_relative_to(p.resolve()) for pair in args.pair for p in pair):
        parser.error("Use fresh output outside the checkout and inputs")
    batches, patches, inputs = {}, {}, {}
    snapshots = Snapshots() if args.isolate else None
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp)
        info = trace["snapshot"](source, args.revision)
        version = None
        for i, (traces, counts) in enumerate(args.pair, 1):
            label = f"B{i}"
            summary = read(counts / "summary.json")
            version = version or summary["version"]
            if info["source"] != summary["control"]["source"] or summary["version"] != version:
                raise ValueError("Different control source or Valgrind version")
            batches[label], failed = collect(traces, counts, source, patches, summary, snapshots)
            reused = {r["id"]: r["reused"] for r in summary["results"] if "reused" in r}
            inputs[label] = dict(traces=str(traces.resolve()), counts=str(counts.resolve()),
                                 control=summary["control"], failed=failed, reused=reused)
            print(label, counts, "from", traces, "failed", failed)
            if reused:
                print(label, "screen only · reused counts for", ", ".join(reused))
        base = None
        if args.base_patch:
            base = meter["batch"]["apply_base"](source, args.base_patch)
            batches = {label: relative_to(rows, base) for label, rows in batches.items()}
            for label, rows in batches.items():
                print(label, "base trial", rows["control"]["id"], rows["control"]["instructions"])
        effects, bundles = evidence(batches)
        pairs = list(interactions(batches))
        dest.mkdir(mode=0o700)
        selected, decisions, fingerprint = propose(source, patches, effects, bundles, dest)
    isolated = isolate(snapshots, batches, inputs, dest) if snapshots else []
    if snapshots:
        print("One-file differences · apply each patch to its starting trial only")
        for p in isolated:
            flags = (" [reused]" if p["reused"] else "") + (" [mixed]" if p["mixed"] else "")
            print(f"{p['patch']} {p['saved']:,} fewer · {p['file']}{flags}")
    print("Whole trials vs their controls · sorted by worst observed change")
    for group, samples in sorted(bundles.items(), key=lambda item: max(x["change"] for x in item[1])):
        labels = " ".join(f"{s['batch']}/{s['trial']} {100*s['change']:+.3f}%" for s in samples)
        print(labels, " · ", " + ".join(patches[m][0] for m in group))
    if pairs:
        print("Measured pairs · positive saves instructions · extra compares with the sum of separate savings")
        for p in pairs:
            print(f"{p['batch']}/{p['trial']} vs {p['left']} and {p['right']} "
                  f"saved {p['saved']:+,} beyond best {p['beyond_best']:+,} extra {p['extra']:+,}")
    print("Patch comparisons within each batch · negative saves instructions")
    for member, samples in sorted(effects.items(), key=lambda item: min(x["change"] for x in item[1])):
        for s in samples:
            note = " · saves work in a losing trial" if s["losing"] and s["delta"] < 0 else ""
            print(f"{s['batch']} {s['trial']} vs {s['without']} {s['delta']:+14,} "
                  f"{100*s['change']:+8.3f}% {member[:10]} {patches[member][0]}{note}")
    print("Proposed experiment · patch compatibility only")
    for member, reason in decisions.items():
        print("+" if member in selected else "-", member[:10], patches[member][0], reason)
    matches = [f"{b}/{r['id']}" for b, rows in batches.items() for r in rows.values() if r["source"] == fingerprint]
    if not selected:
        print("No compatible proposal supported by these comparisons")
    elif matches:
        print("Already measured", *matches)
    else:
        fixed = " --base-patch " + shlex.quote(base["path"]) if base else ""
        print(f"Test with trace-batch.py run SESSION OUT --jobs N{fixed} --ablate --bundle",
              shlex.quote(str(dest)) + "/*.diff")
    plan = dict(inputs=inputs, version=version, batches=batches, effects=effects, decisions=decisions,
                base_patch=base, interactions=pairs, isolated=isolated,
                names={k: v[0] for k, v in patches.items()}, selected=selected, source=fingerprint, matches=matches)
    (dest / "plan.json").write_text(json.dumps(plan, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Mining failed. {exc}")
