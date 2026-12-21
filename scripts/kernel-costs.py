#!/usr/bin/env python3
"""Attribute exclusive instruction costs, compare profiles and model non-overlapping savings."""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
import math
from pathlib import Path
import re
import runpy
import sys

profile = runpy.run_path(str(Path(__file__).with_name("profile-batch.py")))
meter = profile["meter"]


def classify(text, previous):
    op, _, operands = text.partition(" ")
    if op.startswith("j") or op.startswith("loop"):
        return "branch"
    if op in ("call", "ret"):
        return op
    if op in ("push", "pop", "leave"):
        return "frame"
    if op in ("rep", "repz") and "stos" in operands:
        return "fill"
    if op in ("rep", "repz") and "movs" in operands:
        return "copy"
    if op == "lea":
        return "address"
    if op in ("cmp", "test"):
        return "compare"
    if "[" in operands:
        store = "[" in operands.split(",")[0] and op.startswith(("mov", "vmov"))
        if re.search(r"\[(?:rbp|rsp)\b", operands):
            reg = operands.rsplit(",", 1)[-1].strip()
            if store and (reg == "0x0" or (previous and "xor" in previous and
                         previous.split()[-1].split(",") == [reg, reg])):
                return "frame-zero"
            return "stack-store" if store else "stack-access"
        return "store" if store else "memory"
    if op.startswith(("mov", "vmov")):
        return "register-move"
    return "other"


def inspect(folder, match):
    graph = profile["CallGraph"]()
    methods = profile["read_profile"](folder, graph)
    cost = {k: {"unclassified": v} for k, v in methods.items()}
    bodies = defaultdict(list)
    hints = defaultdict(Counter)
    histogram = Counter()
    for total, start, size, name, costs, instructions in profile["disassemble"](folder, graph, match, True):
        if name not in bodies:
            cost[name] = Counter()
        previous = ""
        rows = []
        for pc, text in instructions:
            n = costs.get(pc, 0)
            op = classify(text, previous)
            if n:
                cost[name][op] += n
                row = dict(offset=pc, asm=text, op=op, cost=n)
                if op == "branch":
                    if (text.split()[0] in ("jae", "jbe", "ja", "jb") and previous.startswith("cmp")
                            and "+0x8]" in previous):
                        hints[name]["possible array guards"] += n
                if op.startswith("stack-"):
                    hints[name]["stack accesses including potential spills"] += n
                if op in ("copy", "fill", "frame-zero", "register-move"):
                    hints[name][op] += n
                if start + pc in graph.sites:
                    row["targets"] = dict(graph.sites[start + pc])
                    for target, calls in row["targets"].items():
                        spans = graph.bodies.get(target, ())
                        if op == "call" and len(spans) == 1 and target != name and profile["region"](target) == "Diesis":
                            (begin, end), = spans
                            if end - begin <= 96:
                                hints[name]["small out-of-line call " + target.partition("(")[0]] += calls
                rows.append(row)
            previous = text
        listing = hashlib.sha256(json.dumps(instructions).encode()).hexdigest()
        bodies[name].append(dict(size=size, listing=listing, entries=costs.get(0, 0), total=total, instructions=rows))
    for name, counts in cost.items():
        if sum(counts.values()) != methods[name]:
            raise ValueError(f"Unaccounted cost in {name}")
        histogram.update(counts)
    report = None
    if (folder / "diff.json").exists():
        report = json.loads((folder / "diff.json").read_text())
        trial = report["trial"]
        # Callgrind uses the batch's own probe, distinct from the Cachegrind probe.
        if (trial["runner"] != meter["runner_hash"](folder) or meter["probe_hash"](folder.parent) != meter["probe_hash"](folder)
                or {x["method"]: x["after"] for x in report["methods"] if x["after"]} !=
                    {k: v for k, v in methods.items() if v}):
            raise ValueError("Mismatched trial and profile")
    return dict(total=histogram.total(), histogram=histogram, methods=methods, operations=cost, bodies=bodies,
                advice=hints, trial=report and report["trial"], control=report and report["control"]), report


def aligned(before, after):
    """Compare individual offsets only for unique identical disassemblies, including cold code."""
    deltas = []
    for method in before["bodies"].keys() & after["bodies"].keys():
        left, right = before["bodies"][method], after["bodies"][method]
        if len(left) != 1 or len(right) != 1 or left[0]["listing"] != right[0]["listing"]:
            continue
        a, b = ({r["offset"]: r for r in body["instructions"]} for body in (left[0], right[0]))
        for offset in a.keys() | b.keys():
            delta = b.get(offset, {}).get("cost", 0) - a.get(offset, {}).get("cost", 0)
            if delta:
                row = a.get(offset) or b[offset]
                deltas.append(dict(method=method, offset=offset, asm=row["asm"], op=row["op"], delta=delta))
    return sorted(deltas, key=lambda r: (-abs(r["delta"]), r["method"], r["offset"]))


def fingerprint(before, after):
    """Retain both sets of sites. JIT layout changes make offsets local to one body."""
    changes = []
    for name in before["methods"].keys() | after["methods"].keys():
        a, b = (p["operations"].get(name, {}) for p in (before, after))
        for op in a.keys() | b.keys():
            delta = b.get(op, 0) - a.get(op, 0)
            if delta:
                def sites(report):
                    return sorted(((r["cost"], i, r["offset"]) for i, body in enumerate(report["bodies"].get(name, []))
                                   for r in body["instructions"] if r["op"] == op), reverse=True)
                changes.append(dict(method=name, operation=op, delta=delta,
                                    before_sites=sites(before), after_sites=sites(after)))
    if sum(c["delta"] for c in changes) != after["total"] - before["total"]:
        raise ValueError("Unreconciled regression")
    return sorted(changes, key=lambda r: (-abs(r["delta"]), r["method"], r["operation"]))


def scenario(report, specs):
    """One row per method and disjoint operation. Charge overhead per observed entry."""
    taken = set()
    result = []
    for spec in specs:
        method, operation, hit, fraction, overhead = spec.rsplit(",", 4)
        hit, fraction, overhead = map(float, (hit, fraction, overhead))
        if not (method and 0 <= hit <= 100 and 0 <= fraction <= 100 and math.isfinite(overhead) and overhead >= 0):
            raise ValueError(f"Invalid scenario {spec}")
        keys = {(k, op) for k in report["bodies"] if method.casefold() in k.casefold()
                for op in report["operations"][k] if operation in (op, "*")}
        if not keys or keys & taken:
            raise ValueError(f"Missing or overlapping cost in {spec}")
        taken.update(keys)
        entries = sum(body["entries"] for k in {k for k, _ in keys} for body in report["bodies"][k])
        if not entries and overhead:
            raise ValueError("No entry count for overhead")
        ceiling = sum(report["operations"][k][op] for k, op in keys)
        possible = ceiling * fraction / 100
        charge = overhead * entries
        result.append(dict(spec=spec, exclusive=ceiling, entries=entries, overhead=charge,
                           break_even_hit_pct=100 * charge / possible if possible else None,
                           net=possible * hit / 100 - charge))
    return dict(scenarios=result, maximum=sum(r["exclusive"] for r in result),
                net_pct=100 * sum(r["net"] for r in result) / report["total"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--against", type=Path, help="reference trial with the same control profile")
    p.add_argument("--saved", choices=["current", "reference"], help="model from an existing cost report")
    p.add_argument("--match", default="", help="limit disassembly to matching Diesis methods")
    p.add_argument("--model", action="append", default=[], metavar="METHOD,OP,HIT%,REMOVED%,COST")
    p.add_argument("--top", type=meter["trace"]["positive"], default=10)
    args = p.parse_args()
    if args.saved:
        if args.against or args.match:
            p.error("Use --model alone with a saved report")
        selected = json.loads(args.profile.read_text())[args.saved]
        result = dict(source=str(args.profile), side=args.saved, trial=selected["trial"],
                      control=selected["control"], model=scenario(selected, args.model))
        with args.output.open("x") as out:
            json.dump(result, out, indent=2)
        print("Modeled", result["model"])
        return
    current, report = inspect(args.profile, args.match)
    result = dict(current=current, model=scenario(current, args.model))
    print("Exclusive guest instructions", current["total"], current["histogram"].most_common())
    for n, method, hint in sorted(((n, m, k) for m, h in current["advice"].items()
                                  for k, n in h.items()), reverse=True)[:args.top]:
        print(f'{n:13,}  {method.partition("(")[0]}  {hint}')
    if args.against:
        before, reference = inspect(args.against, args.match)
        if not reference or not report:
            raise ValueError("Use two trials with checked diff.json from the same profile batch")
        result.update(reference=before, changes=fingerprint(before, current),
                      aligned=aligned(before, current), diff=profile["between"](reference, report))
        for row in result["changes"][:args.top]:
            print(f'{row["delta"]:+13,}  {row["method"].partition("(")[0]}  {row["operation"]}')
    if args.model:
        print("Modeled", result["model"])
    with args.output.open("x") as out:
        json.dump(result, out)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(f"Analysis failed. {exc}")
