#!/usr/bin/env python3
"""Locate guest instruction savings and regressions in saved batch binaries."""

import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
import concurrent.futures as futures
import json
import math
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

meter = runpy.run_path(str(Path(__file__).with_name("measure-batch.py")))


def ranges(lines, graph=None):
    # Multiple JIT instantiations can have the same printed signature.
    # Never guess when a range belongs to two different signatures.
    boundaries = defaultdict(Counter)
    for line in lines:
        addr, size, name = line.strip().split(maxsplit=2)
        begin = int(addr, 16)
        if graph is not None:
            graph.bodies[name].add((begin, begin + int(size, 16)))
        boundaries[begin][name] += 1
        boundaries[begin + int(size, 16)][name] -= 1
    points = sorted(boundaries)
    active = Counter()
    names = []
    for point in points:
        active.update(boundaries[point])
        active = +active
        names.append(next(iter(active)) if len(active) == 1 else
                     "[ambiguous JIT]" if active else "[unmapped]")
    return points, names


class CallGraph:
    def __init__(self):
        self.bodies = defaultdict(set)
        self.cost = defaultdict(Counter)
        self.edges = Counter()
        self.inclusive = Counter()
        self.sites = defaultdict(Counter)
        self.pid = None


def exclusive(lines, symbols, graph=None):
    points, names = symbols

    def owner(obj, fn, address):
        if obj != "???":
            return f"[native] {obj} {fn}"
        i = bisect_right(points, address) - 1
        return names[i] if i >= 0 else "[unmapped]"

    by_method = Counter()
    obj = fn = callee_obj = callee_fn = "???"
    arc = None
    total = None
    for line in lines:
        if line.startswith("ob="):
            obj = Path(line[3:].strip()).name
        elif line.startswith("fn="):
            fn = line[3:].strip()
            callee_obj = obj
        elif line.startswith("cob="):
            callee_obj = Path(line[4:].strip()).name
        elif line.startswith("cfn="):
            callee_fn = line[4:].strip()
        elif line.startswith("calls="):
            if arc is not None:
                raise ValueError("Missing inclusive cost for call")
            count, target = line[6:].split()[:2]
            arc = int(count), int(target, 16)
        elif line.startswith("0x"):
            address, _, cost = line.split()
            pc = int(address, 16)
            name = owner(obj, fn, pc)
            if arc is not None:
                # Inclusive call costs would double count instructions.
                if graph is not None:
                    count, target = arc
                    callee = owner(callee_obj, callee_fn, target)
                    if count <= 0 or int(cost) < 0:
                        raise ValueError("Invalid call count or inclusive cost")
                    graph.edges[name, callee] += count
                    graph.inclusive[name, callee] += int(cost)
                    if obj == "???" and name in graph.bodies:
                        graph.sites[pc][callee] += count
                arc = None
                callee_obj = obj
                continue
            by_method[name] += int(cost)
            if graph is not None and obj == "???" and name in graph.bodies:
                graph.cost[name][pc] += int(cost)
        elif line.startswith("totals:"):
            total = int(line.split()[1])
        elif line.startswith("events:") and line.strip() != "events: Ir":
            raise ValueError("Expected only Ir")
    if not total or total != by_method.total() or arc or min(by_method.values()) < 0:
        raise ValueError(f"Exclusive sum {by_method.total()} differs from Callgrind total {total}")
    return dict(by_method)


def read_profile(folder, graph=None):
    with (folder / "profile").open() as stream:
        header = {}
        for line in stream:
            if ": " in line:
                field, value = line.strip().split(":", 1)
                header[field] = value.strip()
            if line.startswith("events:"):
                break
        if (header["positions"] != "instr line" or header["events"] != "Ir"
                or not header["pid"].isdecimal()):
            raise ValueError("Expected uncompressed Callgrind instruction addresses")
        if graph is not None:
            graph.pid = int(header["pid"])
        with (folder / f"perf-{header['pid']}.map").open() as symbols:
            methods = exclusive(stream, ranges(symbols, graph), graph)
    refs, = re.findall(r"I +refs: +([0-9,]+)", (folder / "stderr").read_text())
    if int(refs.replace(",", "")) != sum(methods.values()):
        raise ValueError("Profile and stderr disagree")
    return methods


def runs(by_address):
    """Group adjacent observed addresses with equal execution counts."""
    out = []
    for address, count in sorted(by_address.items()):
        if out and out[-1][2] == count:
            out[-1][1] = address
            out[-1][3] += 1
        else:
            out.append([address, address, count, 1])
    return out


def calls(folder, match, top):
    graph = CallGraph()
    read_profile(folder, graph)
    cost, edges = graph.cost, graph.edges
    chosen = sorted((n for n in cost if match.casefold() in n.casefold()), key=lambda n: -cost[n].total())
    if not chosen:
        raise ValueError(f"No profiled JIT method contains {match!r}")
    for name in chosen[:top]:
        total = cost[name].total()
        entries = sum(c for (_, callee), c in edges.items() if callee == name)
        per = f"{total / entries:,.1f} per entry" if entries else "no entries"
        print(f"{name}\n  self {total:,} · entries {entries:,} · {per}")
        for title, side in (("caller", 1), ("callee", 0)):
            rows = sorted(((pair[1 - side], c) for pair, c in edges.items() if pair[side] == name),
                          key=lambda r: -r[1])
            for other, count in rows[:top]:
                print(f"  {title:6} {count:>13,}  {other.partition('(')[0]}")
        bodies = sorted(graph.bodies[name])
        if any(a[1] > b[0] for a, b in zip(bodies, bodies[1:])):
            print("  Overlapping JIT bodies. Offsets omitted.")
            continue
        for i, (base, limit) in enumerate(bodies, 1):
            pcs = {addr: n for addr, n in cost[name].items() if base <= addr < limit}
            if not pcs:
                continue
            if len(bodies) > 1:
                print(f"  JIT body {i} at {base:#x} · self {sum(pcs.values()):,}")
            print(f"  {'offsets':>15} {'instrs':>6} {'executions':>13} {'cost':>15}")
            for begin, end, count, n in sorted(runs(pcs), key=lambda r: -r[2] * r[3])[:top]:
                print(f"  {begin - base:#7x}-{end - base:#7x} {n:6} {count:13,} {count * n:15,}")
    return 0


def jit_code(folder, pid, wanted):
    """Read x86-64 JIT_CODE_LOAD records from this profile's .NET process."""
    path = folder / f"jit-{pid}.dump"
    if not path.is_file():
        raise ValueError(f"Missing {path.name}. Record a new profile for annotation.")
    data = path.read_bytes()
    if len(data) < 40:
        raise ValueError("Truncated jitdump header")
    magic, version, offset, arch, _, process = struct.unpack_from("<6I", data)
    if (magic, version, arch, process) != (0x4A695444, 1, 62, pid) or not 40 <= offset <= len(data):
        raise ValueError("Expected an x86-64 jitdump from the profiled process")
    code = {}
    while offset < len(data):
        if len(data) - offset < 16:
            raise ValueError("Truncated jitdump record")
        kind, length = struct.unpack_from("<II", data, offset)
        end = offset + length
        if length < 16 or end > len(data):
            raise ValueError("Invalid jitdump record length")
        if kind == 0:
            name_end = data.find(b"\0", offset + 56, end)
            if name_end < 0:
                raise ValueError("Missing jitdump method name")
            address, size = struct.unpack_from("<QQ", data, offset + 32)
            name = data[offset + 56:name_end].decode()
            key = address, name
            # .NET also emits stub reservations without any machine code.
            if key in wanted:
                if name_end + 1 + size > end:
                    raise ValueError("Missing or truncated jitdump method body")
                if key in code:
                    raise ValueError("Duplicate jitdump method at the same address")
                code[key] = data[name_end + 1:name_end + 1 + size]
        offset = end
    return code


def disassemble(folder, graph, match, diesis_only=False):
    """Yield complete, checked method bodies with their exclusive execution counts."""
    profiled = []
    for name, by_address in graph.cost.items():
        if diesis_only and region(name) != "Diesis":
            continue
        if match.casefold() not in name.casefold():
            continue
        bodies = sorted(graph.bodies[name])
        if any(a[1] > b[0] for a, b in zip(bodies, bodies[1:])):
            raise ValueError("Overlapping JIT bodies for the same method")
        for start, limit in bodies:
            costs = {pc - start: n for pc, n in by_address.items() if start <= pc < limit}
            if costs:
                profiled.append((sum(costs.values()), start, limit - start, name, costs))
    if not profiled:
        raise ValueError(f"No method with profiled instructions matches {match!r}")
    dump = jit_code(folder, graph.pid, {(a, n) for _, a, _, n, _ in profiled})
    for total, start, size, name, costs in sorted(profiled, reverse=True):
        code = dump.get((start, name))
        if code is None or len(code) != size:
            raise ValueError("The jitdump and the perf map disagree on method identity or size")
        with tempfile.NamedTemporaryFile(suffix=".bin") as raw:
            raw.write(code)
            raw.flush()
            listing = subprocess.check_output(
                ["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel",
                 "--no-show-raw-insn", "--disassemble-zeroes", raw.name], text=True)
        lines = re.findall(r"^\s*([0-9a-f]+):[ \t]+(.+)$", listing, re.M)
        instructions = [(int(offset, 16), text.strip()) for offset, text in lines]
        if sum(costs.get(offset, 0) for offset, _ in instructions) != total:
            raise ValueError("Disassembly does not account for all measured instructions")
        yield total, start, size, name, costs, instructions


def annotate(folder, match, share, out=sys.stdout):
    """Join exclusive Callgrind costs to the exact machine code of each body."""
    if not 0 <= share <= 100:
        raise ValueError("Use an instruction share between 0 and 100 percent")
    graph = CallGraph()
    read_profile(folder, graph)
    for total, start, size, name, costs, instructions in disassemble(folder, graph, match):
        entered = costs.get(0, 0)
        per = f" · {total / entered:,.1f} per entry" if entered else ""
        print(f"{name}\n{total:,} instructions at {hex(start)}, size {size:#x}, entered {entered:,} times{per}", file=out)
        threshold = total * share / 100
        skipped = 0
        displayed = False
        for offset, instruction in instructions:
            cost = costs.get(offset, 0)
            targets = graph.sites.get(start + offset)
            if cost < threshold:
                skipped += cost
                continue
            if skipped:
                print(f"{'':>14}  ... {skipped:,} elsewhere", file=out)
                skipped = 0
            note = ""
            if targets:
                parts = []
                for callee, count in targets.most_common(2):
                    parts.append(f"{count:,}× {callee.partition('(')[0].rsplit('::', 1)[-1]}")
                note = "    · calls " + ", ".join(parts)
            print(f"{cost:14,}  {offset:5x}  {instruction}{note}", file=out)
            displayed = True
        if skipped:
            print(f"{'':>14}  ... {skipped:,} elsewhere", file=out)
        if not displayed:
            print("No instruction meets the threshold. Lower --share or use --share 0.", file=out)


def region(name):
    if name.startswith("[native]"):
        return "Native " + name.split()[1]
    if name in ("[unmapped]", "[ambiguous JIT]"):
        return name
    if name.startswith("stub "):
        return "Runtime stubs"
    if re.search(r"\[diesis(?:\.\w+)?\] ", name.partition("::")[0], re.I):
        return "Diesis"
    return "Other managed code"


def compare(before, after):
    rows = [dict(method=k, before=before.get(k, 0), after=after.get(k, 0),
                 delta=after.get(k, 0) - before.get(k, 0)) for k in before.keys() | after.keys()]
    saved = -sum(r["delta"] for r in rows if r["delta"] < 0)
    added = sum(r["delta"] for r in rows if r["delta"] > 0)
    groups = defaultdict(Counter)
    for r in rows:
        for metric in ("before", "after", "delta"):
            groups[region(r["method"])][metric] += r[metric]
    return dict(before=sum(before.values()), after=sum(after.values()), saved=saved, added=added, groups=groups,
                delta=added - saved, methods=sorted(rows, key=lambda r: (r["delta"], r["method"])))


def diesis_method(key):
    owner, sep, method = key.partition("::")
    # The return type can include an assembly of its own. Use the
    # last assembly and keep the declaring type, including nesting.
    owner = owner[owner.rfind(" [") + 1:]
    if sep and re.match(r"\[diesis(?:\.\w+)?\] ", owner, re.I) and not key.startswith("[native]"):
        return owner, method.partition("(")[0]
    return None


def families(reports, groups):
    """Combine overloads and explicitly related helpers within each managed type."""
    aliases = {}
    for group in groups:
        names = group.split(",")
        if len(names) < 2 or any(not n.isidentifier() for n in names):
            raise ValueError("Use comma-separated method names in --family")
        for name in names:
            if name in aliases:
                raise ValueError(f"Repeated method in --family: {name}")
            aliases[name] = group
    seen = defaultdict(set)
    parsed = {}
    for report in reports:
        for row in report["methods"]:
            key = row["method"]
            parts = diesis_method(key)
            if parts:
                owner, name = parts
                seen[owner].add(name)
                parsed[key] = owner, name
    for group in groups:
        if not any(names.issuperset(group.split(",")) for names in seen.values()):
            raise ValueError(f"No Diesis type contains all --family names: {group}")
    results = []
    for report in reports:
        before, after = Counter(), Counter()
        for row in report["methods"]:
            key = row["method"]
            if key in parsed:
                owner, name = parsed[key]
                group = aliases.get(name)
                if group and seen[owner].issuperset(group.split(",")):
                    name = group
                key = owner + "::" + name
            before[key] += row["before"]
            after[key] += row["after"]
        combined = compare(before, after)
        if any(report[k] != combined[k] for k in ("before", "after", "delta")):
            raise ValueError("Profile totals disagree")
        results.append(dict(report, **combined))
    return results


def between(reference, candidate):
    """Rebase two profiles sharing the exact same control on the first trial."""
    def extract(report):
        before, after = {}, {}
        for row in report["methods"]:
            name = row["method"]
            if name in after or min(row["before"], row["after"]) < 0:
                raise ValueError("Invalid method counts")
            if row["before"]:
                before[name] = row["before"]
            after[name] = row["after"]
        if sum(before.values()) != report["before"] or sum(after.values()) != report["after"]:
            raise ValueError("Profile totals disagree")
        return before, after

    control, old = extract(reference)
    other, new = extract(candidate)
    if (reference["control"] != candidate["control"] or reference["baseline"] != candidate["baseline"]
            or control != other):
        raise ValueError("The two trials must share a control profile")
    return compare(old, new)


def flow(folder, expected, runner):
    """Recover exclusive work and observed calls from a single saved process."""
    if meter["runner_hash"](folder) != runner:
        raise ValueError(f"Runner differs from the saved profile in {folder}")
    graph = CallGraph()
    methods = read_profile(folder, graph)
    if +Counter(methods) != +Counter(expected):
        raise ValueError(f"Method counts differ from the saved profile in {folder}")
    calls, inclusive, entries = Counter(), Counter(), Counter()
    names = {}
    for key in methods.keys() | {n for edge in graph.edges for n in edge}:
        parts = diesis_method(key)
        names[key] = "::".join(parts) if parts else key
    for (src, dst), n in graph.edges.items():
        edge = names[src], names[dst]
        calls[edge] += n
        inclusive[edge] += graph.inclusive[src, dst]
        entries[names[dst]] += n
    return entries, calls, inclusive


def split_change(before, after, old_calls, new_calls):
    """Price the change in traffic at the old mean. The residual is the rate change."""
    row = dict(before=before, after=after, delta=after - before,
               old_calls=old_calls, new_calls=new_calls, volume=None, rate=None)
    if old_calls and new_calls:
        row["volume"] = round(before * (new_calls - old_calls) / old_calls)
        row["rate"] = row["delta"] - row["volume"]
    return row


def explain(folder, against=None):
    report = json.loads((folder / "diff.json").read_text())
    if against is None or against.resolve() == (folder.parent / "control").resolve():
        against = folder.parent / "control"
        prior = report["baseline"]
        between(report, report)  # Check counts and duplicate signatures before grouping.
    else:
        reference = json.loads((against / "diff.json").read_text())
        prior = reference["trial"]
        report = dict(report, **between(reference, report))
    old, a, ai = flow(against, {r["method"]: r["before"] for r in report["methods"]}, prior["runner"])
    new, b, bi = flow(folder, {r["method"]: r["after"] for r in report["methods"]}, report["trial"]["runner"])
    grouped, = families([report], [])
    owners = defaultdict(Counter)
    methods = []
    for r in grouped["methods"]:
        name = r["method"]
        parts = diesis_method(name)
        owner = parts[0] if parts else region(name)
        for key in ("before", "after", "delta"):
            owners[owner][key] += r[key]
        owners[owner]["saved"] += max(0, -r["delta"])
        owners[owner]["added"] += max(0, r["delta"])
        if parts:
            methods.append(dict(method=name, **split_change(r["before"], r["after"], old[name], new[name])))
    edges = [dict(caller=x, callee=y, **split_change(ai[x, y], bi[x, y], a[x, y], b[x, y]))
             for x, y in sorted(a.keys() | b.keys()) if diesis_method(x) or diesis_method(y)]
    return dict(format="diesis-explanation-v1", input=report["control"]["input"],
                reference=prior["source"], candidate=report["trial"]["source"],
                before=grouped["before"], after=grouped["after"], delta=grouped["delta"],
                owners=dict(owners), methods=methods, inclusive_edges=edges)


def budget(rows, total, goal):
    if not 0 < goal <= 100:
        raise ValueError("Expected a percentage goal in (0,100]")
    available = sum(r["after"] for r in rows)
    required = math.ceil(total * goal / 100)
    return available, required


def show_explanation(result, top, matches=(), goal=None):
    def ranked(rows, key):
        return sorted(rows, key=lambda r: -abs(r[key]))[:top]

    def change(row):
        volume = f"{row['volume']:+14,} {row['rate']:+14,}" if row["volume"] is not None else f"{'unpaired':>29}"
        return f"{row['delta']:+14,} {volume} {row['old_calls']:11,} → {row['new_calls']:11,}"

    if not isinstance(result, dict) or result.get("format") != "diesis-explanation-v1":
        raise ValueError("Expected a saved explanation from profile-batch.py explain")
    chosen = result["methods"]
    if matches:
        selected = set()
        for match in matches:
            hits = {r["method"] for r in chosen if match.casefold() in r["method"].casefold()}
            if not hits:
                raise ValueError(f"No matching Diesis methods for {match!r}")
            selected.update(hits)
        chosen = [r for r in chosen if r["method"] in selected]
    print(f"Whole run {result['before']:,} → {result['after']:,} · net {result['delta']:+,} · negative saves")
    print("Exclusive work by owner · all methods, including new and removed helpers")
    print(f"{'Net':>14} {'Removed':>14} {'Added':>14} {'Remaining':>14}  Owner")
    owners = [dict(owner=k, **v) for k, v in sorted(result["owners"].items())]
    # Rank by gross movement so a near-zero net cannot hide large opposing changes.
    for r in sorted(owners, key=lambda r: -(r["saved"] + r["added"]))[:top]:
        print(f"{r['delta']:+14,} {r['saved']:14,} {r['added']:14,} {r['after']:14,}  {r['owner']}")
    header = f"{'Net':>14} {'Call volume':>14} {'Mean cost':>14} {'Recorded calls':>25}"
    if matches or goal is not None:
        current = sum(r["after"] for r in chosen)
        delta = sum(r["delta"] for r in chosen)
        print(f"Selected {len(chosen)} methods · net {delta:+,} · remaining {current:,} "
              f"({100 * current / result['after']:.3f}% of run)")
    if goal is not None:
        available, required = budget(chosen, result["after"], goal)
        if available < required:
            print(f"Goal {goal:g}% needs {required:,} · short by {required - available:,} "
                  "even removing all selected exclusive work")
        else:
            print(f"Goal {goal:g}% needs {required:,} · remove {100 * required / available:.2f}% "
                  "of selected exclusive work at zero overhead")
        print("Largest current costs · required saving per recorded call if targeting one method alone")
        for r in sorted(chosen, key=lambda r: -r["after"])[:top]:
            per = f"{required / r['new_calls']:,.2f}" if r["new_calls"] else "unknown"
            if r["after"] < required:
                per = "insufficient"
            print(f"{r['after']:14,} {per:>14}  {r['method']}")
    print("Exclusive changes · volume at old mean, then change in mean at new volume")
    print(header + "  Method")
    for sign in (-1, 1):
        for row in ranked((r for r in chosen if sign * r["delta"] > 0), "delta"):
            print(change(row), row["method"])
    opposed = [dict(r, offset=min(abs(r["volume"]), abs(r["rate"]))) for r in chosen
               if r["volume"] is not None and r["volume"] * r["rate"] < 0]
    if opposed:
        print("Opposing effects · largest cancellation first, overlaps the method table")
        for row in ranked(opposed, "offset"):
            print(change(row), row["method"])
    if matches:
        print("Calls into matching methods · inclusive costs overlap, recursion can exceed the whole run")
        print(header + "  Caller → callee")
        for row in ranked((r for r in result["inclusive_edges"] if r["callee"] in selected), "delta"):
            print(change(row), row["caller"], "→", row["callee"])


def recovery(original, candidate, match=None):
    """Two trials sharing one control. Read their costs as original -> control -> candidate."""
    overall = between(original, candidate)
    middle = {r["method"]: r["before"] for r in candidate["methods"]}
    rows = []
    totals = Counter()
    for row in overall["methods"]:
        method = row["method"]
        if match and match.casefold() not in method.casefold():
            continue
        control = middle.get(method, 0)
        prior = control - row["before"]
        change = row["after"] - control
        recovered = max(0, min(prior, -change))
        given_back = max(0, min(-prior, change))
        totals.update(recovered=recovered, remaining=max(0, prior) - recovered,
                      given_back=given_back, extra_saved=max(0, -change) - recovered,
                      extra_added=max(0, change) - given_back, net=change, overall=row["delta"])
        rows.append(dict(method=method, prior=prior, change=change, overall=row["delta"],
                         recovered=recovered, given_back=given_back))
    if not rows:
        raise ValueError(f"No matching signatures for {match!r}")
    return dict(totals, rows=sorted(rows, key=lambda r: (-r["prior"], r["method"])))


def show_recovery(result, top):
    print(f"Prior regressions · {result['recovered']:,} recovered · {result['remaining']:,} still present")
    print(f"Prior savings given back {result['given_back']:,} · additional savings {result['extra_saved']:,} "
          f"· additional costs {result['extra_added']:,}")
    print(f"Net vs control {result['net']:+,} · net vs original {result['overall']:+,}")
    print(f"{'Prior change':>16} {'New change':>16} {'Total change':>16}    previously costlier methods")
    for row in result["rows"][:top]:
        if row["prior"] <= 0:
            break
        print(f"{row['prior']:+16,} {row['change']:+16,} {row['overall']:+16,}    {row['method']}")


def show(result, top, match=None):
    if match:
        subset = [r for r in result["methods"] if match.casefold() in r["method"].casefold()]
        if not subset:
            raise ValueError(f"No matching signatures for {match!r}")
        print(f"Only signatures containing {match!r} · full net {result['delta']:+,}")
        result = compare({r["method"]: r["before"] for r in subset},
                         {r["method"]: r["after"] for r in subset})
    print(f"Callgrind {result['before']:,} → {result['after']:,} · "
          f"saved {result['saved']:,} · added {result['added']:,} · net {result['delta']:+,}")
    for title, sign in [("Savings", -1), ("Regressions", 1)]:
        rows = [r for r in result["methods"] if sign * r["delta"] > 0]
        if sign > 0:
            rows.reverse()
        print(f"{title:16} {'Before':>15} {'After':>15}    method")
        for row in rows[:top]:
            owner, sep, function = row["method"].partition("::")
            method = row["method"] if match else owner + sep + function.partition("(")[0]
            print(f"{row['delta']:+16,} {row['before']:15,} {row['after']:15,}    {method}")
        if rows[top:]:
            print(f"{sum(r['delta'] for r in rows[top:]):+16,}    other {len(rows)-top} methods")
    print("Breakdown of the same total by code owner")
    for name, values in sorted(result["groups"].items(), key=lambda item: item[1]["delta"]):
        print(f"{values['delta']:+16,} {values['before']:15,} {values['after']:15,}    {name}")


def profile(args, row, probe, counts):
    folder = args.output / row["id"]
    binary = args.measurement / row["id"]
    folder.mkdir()
    for name in meter["runner_files"](binary):
        shutil.copyfile(binary / name, folder / name)
    if meter["runner_hash"](folder) != row["runner"]:
        raise ValueError("Saved managed binaries changed")
    shutil.copyfile(probe, folder / probe.name)
    # Mode 1 also writes a jitdump with the code bytes that annotate disassembles.
    env = dict(os.environ, DOTNET_PROCESSOR_COUNT="1", DOTNET_TieredCompilation="0",
               DOTNET_GCRegionRange="0x400000000", DOTNET_PerfMapEnabled="1",
               DOTNET_PerfMapJitDumpPath=str(folder), TMPDIR=str(folder))
    env.update({"DIESIS_" + k: str(v) for k, v in row["settings"].items()})
    with (folder / "stdout").open("x") as out, (folder / "stderr").open("x") as err:
        subprocess.run([args.valgrind, "--tool=callgrind", "--smc-check=all", "--aspace-minaddr=0x100000000",
                        "--instr-atstart=no", "--dump-instr=yes", "--compress-strings=no", "--compress-pos=no",
                        "--callgrind-out-file=profile", "dotnet", "Meter.dll", args.session / "sample.ndjson"],
                       cwd=folder, env=env, stdout=out, stderr=err, check=True)
    meter["check_report"]((folder / "stdout").read_text(), dict(counts=counts, fuel=row["fuel"]))
    methods = read_profile(folder)
    (folder / "methods.json").write_text(json.dumps(methods, indent=2))
    return methods


def record(args):
    summary = json.loads((args.measurement / "summary.json").read_text())
    base = meter["batch"]["control"](args.session)
    if any(base[k] != summary["control"][k] for k in ("input", "source", "binary", "lean", "instrument")):
        raise ValueError("Measurement and session differ")
    if any(k.startswith("DIESIS_") for k in os.environ):
        raise ValueError("Unset DIESIS_* overrides")
    executable = shutil.which(args.valgrind)
    if not executable:
        raise ValueError("Cannot find Valgrind")
    args.valgrind = os.path.abspath(executable)
    if subprocess.check_output([args.valgrind, "--version"], text=True).strip() != summary["version"]:
        raise ValueError("Use the measured Valgrind version")
    selected = {"control", *args.ids}
    rows = {r["id"]: r for r in summary["results"] if r["id"] in selected and "error" not in r}
    if set(rows) != selected or any(not i.isdecimal() for i in args.ids):
        raise ValueError("Select successful numbered trials")
    if any(args.output.is_relative_to(p) for p in (meter["trace"]["ROOT"], args.session, args.measurement)):
        raise ValueError("Use fresh output outside the checkout, session and measurement")
    args.output.mkdir(mode=0o700)
    probe = args.output / "libmeterprobe.so"
    subprocess.run(["cc", "-I", args.include, "-shared", "-fPIC", "-x", "c", "-", "-o", probe],
                   input=b"""#include <valgrind/callgrind.h>
void start_measure(void) { CALLGRIND_START_INSTRUMENTATION; }
void stop_measure(void) { CALLGRIND_STOP_INSTRUMENTATION; }
""", check=True)
    failures = {}
    results = {}
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = {pool.submit(profile, args, row, probe, base["counts"]): k for k, row in rows.items()}
        for job in futures.as_completed(tasks):
            trial = tasks[job]
            try:
                results[trial] = job.result()
                print(trial, "profiled", flush=True)
            except Exception as error:
                failures[trial] = str(error)
                print(trial, error, file=sys.stderr)
    if "control" in results:
        for trial in sorted(results.keys() - {"control"}):
            delta = compare(results["control"], results[trial])
            delta.update(control=summary["control"], trial=rows[trial], baseline=rows["control"])
            (args.output / trial / "diff.json").write_text(json.dumps(delta, indent=2))
            print(trial, rows[trial]["label"])
            show(delta, args.top)
    return int(bool(failures))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    run = commands.add_parser("run", help="profile already measured binaries without rebuilding Diesis")
    run.add_argument("session", type=Path)
    run.add_argument("measurement", type=Path)
    run.add_argument("output", type=Path)
    run.add_argument("--ids", required=True, nargs="+")
    run.add_argument("--jobs", type=meter["trace"]["positive"], required=True)
    run.add_argument("--valgrind", default="valgrind")
    run.add_argument("--include", type=Path, default=Path("/usr/include"))
    view = commands.add_parser("show", help="read the saved comparison offline")
    view.add_argument("diff", type=Path)
    comparison = view.add_mutually_exclusive_group()
    comparison.add_argument("--against", type=Path, help="use another trial from the same profile run as the baseline")
    comparison.add_argument("--original", type=Path, help="track earlier gains and losses using a trial of the old code")
    view.add_argument("--match", help="isolate matching methods and print their full signatures")
    view.add_argument("--by-name", action="store_true", help="net Diesis overloads within each declaring type")
    view.add_argument("--family", action="append", default=[], metavar="METHOD,HELPER",
                      help="net related Diesis methods within each type, implies --by-name, repeatable")
    graph = commands.add_parser("calls", help="entries, callers, callees and hottest address ranges offline")
    graph.add_argument("folder", type=Path, help="a profiled trial folder holding profile and perf-PID.map")
    graph.add_argument("--match", required=True, help="case-insensitive part of the method signature")
    why = commands.add_parser("explain", help="separate call volume from cost per call on saved profiles")
    why.add_argument("trial", type=Path, help="profiled trial directory or a saved explanation JSON")
    why.add_argument("--against", type=Path, help="earlier trial directory from the same run, default control")
    why.add_argument("--match", action="append", default=[], help="include matching methods and incoming calls, repeat for a union")
    why.add_argument("--goal", type=float, help="test an exclusive instruction budget as a percentage of this run")
    why.add_argument("--save", type=Path, help="save the full explanation for instant offline queries")
    for cmd in (run, view, graph, why):
        cmd.add_argument("--top", type=meter["trace"]["positive"], default=10)
    notes = commands.add_parser("annotate", help="list one method's instructions with their counts offline")
    notes.add_argument("profiled", type=Path, help="a trial folder profiled with this version, such as profiles/004")
    notes.add_argument("--match", required=True, help="case-insensitive part of the method signature")
    notes.add_argument("--share", type=float, default=0.05,
                       help="hide instructions below this percent of the method, default 0.05")
    args = parser.parse_args()
    if hasattr(args, "trial"):
        if args.trial.is_file():
            if args.against or args.save:
                why.error("Use --against and --save only with a trial directory")
            result = json.loads(args.trial.read_text())
        else:
            result = explain(args.trial, args.against)
        show_explanation(result, args.top, args.match, args.goal)
        if args.save:
            with args.save.open("x") as out:
                json.dump(result, out, indent=2)
        return 0
    if hasattr(args, "profiled"):
        annotate(args.profiled, args.match, args.share)
        return 0
    if hasattr(args, "folder"):
        return calls(args.folder, args.match, args.top)
    if hasattr(args, "diff"):
        result = json.loads(args.diff.read_text())
        original = json.loads(args.original.read_text()) if args.original else None
        if args.against:
            reference = json.loads(args.against.read_text())
            result = between(reference, result)
            print(f"Before {args.against} → after {args.diff}")
        if args.by_name or args.family:
            if original is not None:
                between(original, result)  # Validate full signatures before any grouping.
                original, result = families([original, result], args.family)
            else:
                result, = families([result], args.family)
            print("Net by declaring type and method · related names grouped only when requested")
        if args.original:
            print(f"Original {args.original} → shared control → candidate {args.diff}")
            show_recovery(recovery(original, result, args.match), args.top)
        show(result, args.top, args.match)
        return 0
    for key in ("session", "measurement", "output"):
        setattr(args, key, getattr(args, key).resolve())
    return record(args)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Profile failed. {exc}")
