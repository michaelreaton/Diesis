#!/usr/bin/env python3
"""Revisit archived changes or compare matched kernel event counts without compiling."""

import argparse
from collections import defaultdict
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

EVENTS = {21: "checked application inferences", 19: "checked arguments", 2: "application intern attempts",
          4: "new applications", 24: "comparison bodies", 26: "folded weak-head requests", 27: "delta requests"}


def paired(text):
    """Import paired.py output. Older ledgers identified operations by column index."""
    rows = {}
    scope = None
    for line in text.splitlines():
        match = re.fullmatch(r"detail (.+) (\d+) fuel \d+ traverse \d+", line)
        if match:
            scope, count = match.groups()
            if scope in rows or not int(count):
                raise ValueError("Invalid matched scope")
            rows[scope] = dict(declarations=int(count), events={})
        elif line.startswith("top1000 "):
            scope = None
        elif scope and line[:1].isdecimal():
            code, left, right, ratio = line.split()
            name = EVENTS[int(code)]
            events = rows[scope]["events"]
            a, b = int(left), int(right)
            if name in events or min(a, b) < 0 or not b or round(a / b, 3) != float(ratio):
                raise ValueError("Invalid paired counts")
            events[name] = [a, b]
    if not rows or any(set(r["events"]) != set(EVENTS.values()) for r in rows.values()):
        raise ValueError("Incomplete paired ledger")
    return rows


def compare(left, right):
    """Two independently exported event censuses must use the same declaration population."""
    if not re.fullmatch("[a-f0-9]{64}", left["input"]) or left["input"] != right["input"]:
        raise ValueError("Different or invalid input")
    if left["scopes"].keys() != right["scopes"].keys() or not left["scopes"]:
        raise ValueError("Different scopes")
    result = {}
    for name, a in left["scopes"].items():
        b = right["scopes"][name]
        if (a["declarations"] != b["declarations"] or type(a["declarations"]) is not int or a["declarations"] < 1
                or not re.fullmatch("[a-f0-9]{64}", a["population"]) or a["population"] != b["population"]
                or not a["events"] or a["events"].keys() != b["events"].keys()):
            raise ValueError(f"Unmatched declarations or events in {name}")
        result[name] = dict(declarations=a["declarations"], population=a["population"],
                            events={k: [v, b["events"][k]] for k, v in a["events"].items()})
    return result


def gaps(scopes):
    for scope, row in scopes.items():
        for name, (a, b) in row["events"].items():
            if type(a) is not int or type(b) is not int or min(a, b) < 0:
                raise ValueError("Invalid counts")
            yield dict(scope=scope, operation=name, left=a, right=b, ratio=a/b if b else None,
                       excess=a-b, excess_per_declaration=(a-b)/row["declarations"])


def edits(raw):
    """Signed changed lines keyed by file, independent of line numbers and context."""
    file = None
    result = set()
    for line in raw.splitlines():
        if line.startswith(b"+++ b/"):
            file = line[6:].split(b"\t")[0]
        elif line.startswith((b"--- ", b"diff --git ")):
            file = None
        elif file and line[:1] in (b"+", b"-") and line[1:].strip() not in (b"", b"{", b"}"):
            result.add((file, line[:1], line[1:].strip()))
    return result


def history(plans, query, source, ledger=None, archive=None, *, contents=None):
    samples = defaultdict(list)
    if contents is None:
        contents = {}
    missing = 0
    for path in plans:
        plan = json.loads(path.read_text())
        for digest, effects in plan["effects"].items():
            for effect in effects:
                label = effect["batch"]
                batch = plan["batches"][label]
                info = plan["inputs"][label]
                # Rebased plans store the reference under "control" while
                # marginal comparisons keep the standalone trial's id.
                without = effect["without"]
                before = batch["control"] if without == batch["control"].get("id", "control") else batch[without]
                baseline = before["source"]
                row = batch[effect["trial"]]
                if row["instructions"] - before["instructions"] != effect["delta"]:
                    raise ValueError("Inconsistent archived effect")
                folder = Path(info["traces"]) / effect["trial"]
                if digest not in contents and (folder / "members.json").is_file():
                    offset = 0
                    for item in json.loads((folder / "members.json").read_text()):
                        if item["sha256"] == digest:
                            with (folder / "idea.diff").open("rb") as f:
                                f.seek(offset)
                                data = f.read(item["size"])
                            if hashlib.sha256(data).hexdigest() != digest:
                                raise ValueError("Changed archive member")
                            contents[digest] = data
                            break
                        offset += item["size"]
                samples[digest].append(dict(name=plan["names"][digest], source=baseline,
                    input=info["control"]["input"], metric="guest instructions", change_pct=100*effect["delta"]/batch["control"]["instructions"],
                    reused=any(k in info.get("reused", {}) for k in (effect["trial"], without)),
                    losing_bundle=effect["losing"], origin=f'{path}:{label}/{effect["trial"]}'))
    if ledger:
        with ledger.open() as stream:
            for row in csv.DictReader(stream):
                if row["use"] != "screen":
                    continue
                file = (archive / row["search"] / (row["trial"] + ".diff")).resolve()
                if not file.is_relative_to(archive.resolve()) or not file.is_file():
                    missing += 1
                    continue
                raw = file.read_bytes()
                digest = hashlib.sha256(raw).hexdigest()
                contents[digest] = raw
                samples[digest].append(dict(name=file.name, source=row["baseline"], input=row["input"],
                    metric="CPU", change_pct=float(row["cpu_pct"]), origin=str(file)))
    target = edits(query) if query else set()
    results = []
    for digest, records in samples.items():
        item = dict(sha256=digest, observations=records, available=digest in contents)
        if query:
            old = edits(contents.get(digest, b""))
            item["exact"] = digest == hashlib.sha256(query).hexdigest()
            item["similarity"] = len(target & old) / max(1, len(target | old))
            if not item["exact"] and not item["similarity"]:
                continue
        if source and digest in contents:
            def applies(reverse):
                args = ["git", "apply", "--no-index", "--check"] + (["--reverse"] if reverse else []) + ["-"]
                return subprocess.run(args, cwd=source, input=contents[digest], stderr=subprocess.PIPE).returncode == 0
            item["state"] = "applicable" if applies(False) else "reverse applies" if applies(True) else "conflict"
        item["sign_change"] = any(min(group) < 0 < max(group) for metric in {r["metric"] for r in records}
                                  if (group := [r["change_pct"] for r in records if r["metric"] == metric]))
        results.append(item)
    results.sort(key=lambda x: (not x.get("exact"), -x.get("similarity", 0), not x["sign_change"],
                                x.get("state") != "applicable", x["sha256"]))
    return dict(distinct=len(samples), missing=missing, results=results)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    modes = p.add_subparsers(dest="mode", required=True)
    cross = modes.add_parser("compare")
    inputs = cross.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--paired", type=Path)
    inputs.add_argument("--census", type=Path, nargs=2)
    revisit = modes.add_parser("history")
    revisit.add_argument("--plan", type=Path, action="append", default=[])
    revisit.add_argument("--legacy", nargs=2, type=Path, metavar=("LEDGER", "ARCHIVE"))
    revisit.add_argument("--patch", type=Path)
    revisit.add_argument("--source", type=Path)
    args = p.parse_args()
    if args.mode == "compare":
        if args.paired:
            raw = args.paired.read_bytes()
            scopes = paired(raw.decode())
            result = dict(left="Diesis", right="Leck", archive=hashlib.sha256(raw).hexdigest())
        else:
            a, b = (json.loads(path.read_text()) for path in args.census)
            scopes = compare(a, b)
            result = dict(left=a["kernel"], right=b["kernel"], input=a["input"])
        result.update(scopes=scopes, gaps=list(gaps(scopes)))
        for r in result["gaps"]:
            print(r["scope"], r["operation"], f'{r["excess"]:+,}')
    else:
        if not args.plan and not args.legacy:
            p.error("Supply --plan or --legacy")
        result = history(args.plan, args.patch.read_bytes() if args.patch else None, args.source,
                         *(args.legacy or (None, None)))
        print(result["distinct"], "distinct changes,", len(result["results"]), "matches,", result["missing"], "missing")
        for r in result["results"][:10]:
            print(r["sha256"][:12], r.get("state", ""), r["observations"][0]["name"], r.get("similarity", ""))
    with args.output.open("x") as out:
        json.dump(result, out, indent=2, allow_nan=False)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError) as exc:
        sys.exit(f"History failed. {exc}")
