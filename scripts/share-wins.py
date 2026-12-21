#!/usr/bin/env python3
"""Export verified improvements from a running or finished source campaign for other agents."""

import argparse
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).parent
live = runpy.run_path(str(here / "batch-status.py"))
combine = runpy.run_path(str(here / "combine-batch.py"))
meter = live["meter"]


def reconstruct(root, row, session, source, work):
    if row["settings"]:
        raise ValueError("Only source patches can be shared")
    if row["id"] == "control":
        if row["source"] != session["source"]:
            raise ValueError("Different control")
        return source
    trial = root / row["id"]
    spec = meter["trial_input"](trial, root.name == "sources")
    if any(session[k] != spec[k] for k in ("input", "counts", "lean", "instrument")):
        raise ValueError("Different trial session")
    if spec["source"] != row["source"] or spec["settings"] or spec.get("fuel", row["fuel"]) != row["fuel"]:
        raise ValueError("Different source, settings or fuel")
    work.mkdir()
    with (work / "log").open("x") as log:
        return meter["stage_trial"](trial, spec, source, work, log)


def share(campaign, session, dest):
    plan = json.loads((campaign / "plan.json").read_text())
    report = live["snapshot"](campaign / "measure", plan["reference"], session)
    if not report["ready"]:
        raise ValueError("Campaign reference has no validated count yet")
    rows = {item["id"]: item for item in report["rows"]}
    ref = rows[plan["reference"]]
    candidates = [r for k, r in rows.items() if k in plan["groups"] and r["saved"] > 0]
    if not candidates:
        return [], report["failed"]
    if any(dest.resolve().is_relative_to(p) for p in (meter["trace"]["ROOT"], campaign.resolve())):
        raise ValueError("Choose a fresh directory outside the checkout and campaign")
    root = campaign / ("sources" if (campaign / "sources").is_dir() else "trace")
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        work = Path(tmp)
        original = work / "original"
        original.mkdir()
        revision = session["revision"]
        control = meter["trace"]["snapshot"](original, None if revision == "worktree" else revision)
        if control["source"] != session["source"]:
            raise ValueError("Different frozen source")
        base = reconstruct(root, ref, session, original, work / "ref")
        out = work / "out"
        out.mkdir()
        index = []
        for row in candidates:
            slot = row["id"]
            trial = work / slot
            trial.mkdir()
            winner = reconstruct(root, row, session, original, trial / "candidate")
            a, b = trial / "a", trial / "b"
            shutil.copytree(base, a)
            if winner == original:
                shutil.copytree(original, b)
            else:
                winner.rename(b)
            target = out / slot
            target.mkdir()
            meta = dict(reference=ref, candidate=row, input=report["input"],
                        campaign=str(campaign.resolve()), provisional=True)
            # Reapply both the whole diff and its file parts, checking the
            # measured fingerprint. The common baseline is never included.
            combine["export"](trial, a, b, target, meta)
            if meta["source"] != row["source"]:
                raise ValueError("Export differs from the measured source")
            index.append(dict(row, patch=f"{slot}/combined.diff", sha256=meta["sha256"]))
        (out / "wins.json").write_text(json.dumps(dict(reference=ref, input=report["input"], wins=index,
                                                       failed=report["failed"], pending=report["pending"],
                                                       provisional=True), indent=2))
        if dest.exists() or dest.is_symlink():
            raise ValueError("Choose a fresh exchange directory")
        out.rename(dest)
        return index, report["failed"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("session", type=Path)
    parser.add_argument("campaign", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = args.session.resolve()
    if args.output.resolve().is_relative_to(source):
        raise ValueError("Choose output outside the session")
    base = meter["batch"]["control"](source)
    wins, failures = share(args.campaign, dict(base, path=str(source)), args.output)
    for row in wins:
        print(row["id"], row["source"][:12], f"{row['saved_pct']:+.4f}% provisional", args.output / row["patch"])
    print(f"{len(wins)} improvements exported, {len(failures)} failures excluded")
    return int(bool(failures))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Cannot share wins. {exc}")
