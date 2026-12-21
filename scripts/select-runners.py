#!/usr/bin/env python3
"""Collect measured runners from trusted batches for one fresh replay."""

import argparse
import fcntl
import json
from pathlib import Path
import runpy
import sys

meter = runpy.run_path(str(Path(__file__).with_name("measure-batch.py")))


def select(base, trials):
    """Give each selection a new id. The first archive supplies the control."""
    archives = {}
    selected = {}
    version = None
    for key, path, slot in trials:
        if not key.isdecimal() or key in selected or not slot.isdecimal():
            raise ValueError("Use distinct decimal trial ids and decimal source slots")
        path = Path(path).resolve()
        if path not in archives:
            data = json.loads((path / "summary.json").read_text())
            if version is None:
                version = data["version"]
            rows = meter["replay_rows"](data, base, version)
            for field in ("binary", "input"):
                if data["control"][field] != base[field]:
                    raise ValueError(f"Different original {field} in {path}")
            archives[path] = rows
            if not selected:
                selected["control"] = path / "control", rows["control"]
        row = archives[path].get(slot)
        if not row or "error" in row:
            raise ValueError(f"Missing or failed trial {path}/{slot}")
        selected[key] = path / slot, row
    if not selected:
        raise ValueError("Select at least one trial")
    return version, selected


def collect(base, trials, output):
    version, selected = select(base, trials)
    output.mkdir(mode=0o700)
    rows = []
    for key, (saved, prior) in selected.items():
        folder = output / key
        folder.mkdir()
        row = dict(id=key, label=prior["label"], selected_from=str(saved))
        expected = base if key == "control" else dict(prior, counts=base["counts"])
        meter["reuse"](saved, folder, prior, expected, row)
        rows.append(row)
    # Only a complete set can be replayed. Keep the old counts for validation.
    control = {k: base[k] for k in ("input", "source", "binary", "instrument", "lean")}
    summary = dict(version=version, control=control, results=rows)
    (output / "summary.json").write_text(json.dumps(summary, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("session", type=Path, help="original session shared by all measurements")
    parser.add_argument("output", type=Path)
    parser.add_argument("--trial", nargs=3, action="append", required=True, metavar=("ID", "BATCH", "SLOT"))
    args = parser.parse_args()
    session, output = args.session.resolve(), args.output.resolve()
    protected = [session, meter["trace"]["ROOT"], *(Path(p).resolve() for _, p, _ in args.trial)]
    if any(output.is_relative_to(p) for p in protected):
        parser.error("Use fresh output outside the session, checkout and archives")
    with (session / "lock").open() as lock:
        fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        collect(meter["batch"]["control"](session), args.trial, output)
    print(f"Selected {len(args.trial)} trials plus control. Replay to measure them together.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(f"Selection failed. {exc}")
