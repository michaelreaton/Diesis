#!/usr/bin/env python3
"""Count repeated requests and equal application results on a private V5 diagnostic build."""

import argparse
from collections import Counter, defaultdict
import fcntl
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile

batch = runpy.run_path(str(Path(__file__).with_name("trace-batch.py")))
trace = batch["trace"]


def instrument(core):
    store = core / "ValueStore.cs"
    (core / "KernelRepeats.cs").write_bytes(Path(__file__).with_name("KernelRepeats.cs").read_bytes())
    for method in ("ResetSession(int maxRetainedValues = 131_072, bool compactNow = true)",
                   "ResetForCompaction()", "NextDeclaration()"):
        trace["inject"](store, "public void " + method + "\n    {", "ForgetRequests();")
    for arity in (1, 2):
        args = "uint headValId, uint arg0" + (", uint arg1" if arity == 2 else "")
        call = args.replace("uint ", "")
        name = f"MkApp{arity}"
        signature = f"public uint {name}({args})"
        code = store.read_text()
        if code.count(signature) != 1:
            raise ValueError(f"Review {name} instrumentation")
        key = call + (", 0" if arity == 1 else "")
        store.write_text(code.replace(signature,
            f'{signature} => ObserveApp("{name}", {key}, Observed{name}({call}));\n'
            f'    private uint Observed{name}({args})'))
    # Only the V5 loop. The source also includes a pre-V5 implementation.
    path = core / "ValueChecker.Infer.cs"
    body = path.read_text()
    loop = body.index("private uint InferAppSpecialized<")
    start = body.index("uint argValue = ValueStore.DummyVal;", loop)
    end = body.index("if (!needsValue)", start)
    if "else if (argValue != ValueStore.DummyVal)" not in body[end:body.index("i++;", end)]:
        raise ValueError("Review argument instrumentation")
    path.write_text(body[:start] + "long beforeArg = ValueStore.Allocations;\n                    " + body[start:end]
                    + "ValueStore.ObserveArgument(needsValue, argValue, beforeArg);\n                    " + body[end:])
    trace["inject"](core / "ValueChecker.Eval.cs", "private uint Eval(ExprId expr, uint envId, uint subId)\n    {",
                    '_store.ObserveRequest("Eval." + _a[expr].Tag, expr.Value, envId, subId);')
    trace["inject"](core / "ValueChecker.DefEq.cs", "private bool IsDefEqBody(uint t, uint s)\n    {",
                    '_store.ObserveRequest("IsDefEqBody", t, s, 0);')


def summarize(text, data):
    totals = defaultdict(Counter)
    sites = {}
    for line in text.splitlines():
        if line.startswith("REPEAT "):
            _, kind, site, *values = line.split()
            row = dict(zip(("requests", "repeated", "same_id", "different_id", "other_key"), map(int, values), strict=True))
            key = kind + "/" + site
            if (key in sites or min(row.values()) < 0 or row["repeated"] + row["other_key"] > row["requests"]
                    or (kind.startswith("MkApp") and row["same_id"] + row["different_id"] != row["repeated"])):
                raise ValueError("Inconsistent observations")
            sites[key] = row
            totals[kind].update(row)
    if not totals or sum(v["requests"] for k, v in totals.items() if k.startswith("Eval.")) != sum(
            v["calls"] for k, v in data["edge"].items() if k.endswith(">Eval")):
        raise ValueError("Missing observations or mismatched Eval calls")
    arguments, = [line for line in text.splitlines() if line.startswith("ARGUMENTS ")]
    slots, erased, discarded, allocating = map(int, arguments.split()[1:])
    if not 0 <= allocating <= discarded <= erased <= slots:
        raise ValueError("Inconsistent argument accounting")
    return dict(totals=totals, sites=sites, uses=data["uses"], created=data["created"],
                arguments=dict(slots=slots, erased=erased, available_but_erased=discarded,
                               erased_with_allocations=allocating))


def probe(args):
    session = args.session.resolve()
    ref = json.loads(args.reference.read_text())
    trace["validate"](ref)
    if ref["settings"] or any(k.startswith("DIESIS_") for k in os.environ):
        raise ValueError("Use a trial without runtime overrides")
    with (session / "lock").open() as lock, tempfile.TemporaryDirectory() as tmp:
        fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        base = batch["control"](session)
        trace["compare"](base, ref)
        work = Path(tmp)
        rev = base["revision"]
        if trace["snapshot"](work, None if rev == "worktree" else rev)["source"] != base["source"]:
            raise ValueError("Different session source")
        for patch in args.patch:
            batch["apply_base"](work, patch)
        if trace["fingerprint"](work) != ref["source"]:
            raise ValueError("Supply patches for the reference trace in order")
        instrument(work / "src/Diesis.Core")
        binary = trace["build_trace"](work, base["lean"])
        text = trace["execute"](binary, session / "sample.ndjson", {})
        data = trace["parse"](text)
        for field in ("counts", "fuel", "created", "uses", "edge", "value", "shape"):
            if data[field] != ref[field]:
                raise ValueError(f"Diagnostic changed {field}")
        return dict(**{k: ref[k] for k in ("input", "source", "lean", "counts", "fuel")}, **summarize(text, data))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("session", type=Path)
    cli.add_argument("reference", type=Path, help="matching trace.json or control.json")
    cli.add_argument("output", type=Path)
    cli.add_argument("--patch", action="append", type=Path, default=[])
    args = cli.parse_args()
    try:
        result = probe(args)
        with args.output.open("x") as out:
            json.dump(result, out, indent=2)
        print(json.dumps(result["totals"], indent=2))
    except (OSError, ValueError, KeyError) as exc:
        sys.exit(f"Probe failed. {exc}")
