#!/usr/bin/env python3
"""Combine independent patches on one control and split the result for ablation."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

batch = runpy.run_path(str(Path(__file__).with_name("trace-batch.py")))
trace = batch["trace"]


def files(root):
    result = {}
    for path in root.rglob("*"):
        name = path.relative_to(root)
        if path.is_symlink():
            raise ValueError(f"Unsupported symlink {name}")
        if path.is_dir():
            continue
        if not path.is_file() or (name.parts[0] != "src" and str(name) not in
                                  {"global.json", "Directory.Build.props", ".editorconfig"}):
            raise ValueError(f"Outside build inputs or irregular file {name}")
        result[name] = (path.read_bytes(), path.stat().st_mode & 0o111)
    return result


def overlay(base, merged, incoming, original):
    """Conflicts keep the entire file from the higher-priority candidate."""
    changes = files(incoming)
    actions = {}
    for name in sorted(original.keys() | changes.keys()):
        old, new = original.get(name), changes.get(name)
        if old == new:
            continue
        if new and new[1] != (old[1] if old else 0):
            raise ValueError(f"Unsupported mode change {name}")
        if any(item and b"\0" in item[0] for item in (old, new)):
            raise ValueError(f"Unsupported binary edit {name}")
        dest = merged / name
        current = dest.read_bytes() if dest.exists() else None
        before = old[0] if old else None
        after = new[0] if new else None
        if current == after:
            action = "duplicate"
        elif current == before:
            if after is None:
                dest.unlink()
            else:
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(incoming / name, dest)
            action = "take"
        elif None in (before, current, after):
            action = "conflict"
        else:
            result = subprocess.run(["git", "merge-file", "-p", dest, base / name, incoming / name],
                                    stdout=subprocess.PIPE)
            if not 0 <= result.returncode <= 127:
                result.check_returncode()
            if result.returncode:
                action = "conflict"
            elif result.stdout == current:
                action = "duplicate"
            else:
                dest.write_bytes(result.stdout)
                action = "merge"
        actions[str(name)] = action
    if not actions:
        raise ValueError("Empty standalone patch")
    return actions


def export(work, base, merged, output, plan):
    diff = subprocess.run(["git", "diff", "--no-index", "--no-prefix", "--no-renames", "--no-color",
                           "--no-ext-diff", "--no-textconv", "--binary", "--", "a", "b"],
                          cwd=work, stdout=subprocess.PIPE)
    if diff.returncode == 0:
        raise ValueError("No changes to export")
    if diff.returncode != 1:
        diff.check_returncode()
    combined = output / "combined.diff"
    combined.write_bytes(diff.stdout)
    parts = output / "parts"
    parts.mkdir()
    paths = []
    plan["parts"] = {}
    for i, chunk in enumerate(re.split(rb"(?m)(?=^diff --git )", diff.stdout)[1:], 1):
        stats = subprocess.check_output(["git", "apply", "--numstat", "-z", "-"], cwd=work, input=chunk)
        record, end = stats.split(b"\0")
        added, deleted, name = record.split(b"\t", 2)
        if end or not added.isdigit() or not deleted.isdigit():
            raise ValueError("Expected one text file per part")
        path = parts / f"{i:03}-{Path(name.decode()).name}.diff"
        path.write_bytes(chunk)
        paths.append(path)
        plan["parts"][path.name] = dict(file=name.decode(), sha256=hashlib.sha256(chunk).hexdigest())
    plan["source"] = trace["fingerprint"](merged)
    plan["sha256"] = hashlib.sha256(diff.stdout).hexdigest()
    for label, group in (("whole", [combined]), ("split", paths)):
        trial = work / label
        staged = shutil.copytree(base, trial / "source")
        with (trial / "log").open("w") as log:
            applied, digest = batch["apply_group"](staged, trial, group, log)
        if applied != plan["source"] or digest != plan["sha256"]:
            raise ValueError(f"Failed to reconstruct {label} patch")
    (output / "plan.json").write_text(json.dumps(plan, indent=2) + "\n")


def edit_ranges(diff):
    """Yield zero-based old and new slices from a zero-context Git diff."""
    for hunk in re.finditer(rb"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", diff, re.M):
        a, removed, b, added = (int(n or 1) for n in hunk.groups())
        a -= int(removed > 0)
        b -= int(added > 0)
        # Adjacent tuning constants commonly appear in one replacement.
        if removed == added:
            for i in range(removed):
                yield a + i, 1, b + i, 1
        else:
            yield a, removed, b, added


def edit_trials(work, output, plan):
    """Rebuild independent full patches so adjacent edits never invalidate context."""
    parts = [(item["file"], (output / "parts" / name).read_bytes())
             for name, item in plan["parts"].items()]
    trials = output / "edits"
    trials.mkdir()
    edits = {}
    for index, (name, _) in enumerate(parts):
        old, new = work / "a" / name, work / "b" / name
        command = ["git", "diff", "--no-index", "--no-prefix", "--no-color",
                   "--no-ext-diff", "--no-textconv", "--", "a/" + name, "b/" + name]
        if old.exists() and new.exists():
            # Git counts LF only. A bare CR may be part of a source line.
            with old.open("rb") as a_file, new.open("rb") as b_file:
                before, after = a_file.readlines(), b_file.readlines()
            diff = subprocess.run(command[:2] + ["-U0", "--inter-hunk-context=0"] + command[2:],
                                  cwd=work, stdout=subprocess.PIPE)
            if diff.returncode != 1:
                raise ValueError(f"Cannot split edits in {name}")
            ranges = list(edit_ranges(diff.stdout))
            if not ranges:
                raise ValueError(f"No text edits in {name}")
        else:
            ranges = [None]  # New and deleted files stay atomic.
        for span in ranges:
            label, replacement = name, b""
            if span is not None:
                a, removed, b, added = span
                label = f"{name} -{a + bool(removed)},{removed} +{b + bool(added)},{added}"
                try:
                    new.write_bytes(b"".join(after[:b] + before[a:a+removed] + after[b+added:]))
                    delta = subprocess.run(command, cwd=work, stdout=subprocess.PIPE)
                    if delta.returncode not in (0, 1):
                        delta.check_returncode()
                    replacement = delta.stdout
                finally:
                    new.write_bytes(b"".join(after))
            raw = b"".join(replacement if i == index else part for i, (_, part) in enumerate(parts))
            trial = f"without-{len(edits)+1:03}.diff"
            if raw:
                (trials / trial).write_bytes(raw)
            edits[trial] = dict(file=label, sha256=hashlib.sha256(raw).hexdigest() if raw else None)
    if any(v["sha256"] is None for v in edits.values()) and len(edits) != 1:
        raise ValueError("An omission unexpectedly removed all changes")
    plan["edits"] = edits
    (output / "plan.json").write_text(json.dumps(plan, indent=2) + "\n")


def combine(dest, patches, revision=None, salvage=False, base_patch=None, by_edit=False):
    if dest.resolve().is_relative_to(trace["ROOT"]):
        raise ValueError("Use fresh output outside the checkout")
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        work = Path(tmp)
        base = work / "a"
        base.mkdir()
        plan = dict(control=trace["snapshot"](base, revision), salvage=salvage, inputs=[])
        if base_patch:
            plan["base_patch"] = batch["apply_base"](base, base_patch)
        original = files(base)
        merged = shutil.copytree(base, work / "b")
        for path in patches:
            raw = path.read_bytes()
            with tempfile.TemporaryDirectory(dir=work) as folder:
                incoming = shutil.copytree(base, Path(folder) / "source")
                result = subprocess.run(["git", "apply", "--no-index", "-"], input=raw, cwd=incoming,
                                        stderr=subprocess.PIPE)
                if result.returncode:
                    raise ValueError(f"{path} must apply independently. {result.stderr.decode(errors='replace')}")
                candidate = shutil.copytree(merged, Path(folder) / "candidate")
                actions = overlay(base, candidate, incoming, original)
                if not salvage and "conflict" in actions.values():
                    actions = {name: "withheld" if action in ("take", "merge") else action
                               for name, action in actions.items()}
                else:
                    shutil.rmtree(merged)
                    candidate.rename(merged)
            plan["inputs"].append(dict(path=str(path.resolve()), sha256=hashlib.sha256(raw).hexdigest(),
                                       actions=actions))
        output = work / "output"
        output.mkdir(mode=0o700)
        export(work, base, merged, output, plan)
        if by_edit:
            edit_trials(work, output, plan)
        dest.mkdir(mode=0o700)
        for path in output.iterdir():
            path.rename(dest / path.name)
    return plan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("patches", type=Path, nargs="+", help="trusted standalone patches, highest priority first")
    parser.add_argument("--revision", help="common control commit, defaults to worktree")
    parser.add_argument("--base-patch", type=Path, help="apply this common patch before merging the deltas")
    parser.add_argument("--salvage", action="store_true",
                        help="also keep independent files from conflicting patches, which may break dependencies")
    args = parser.parse_args()
    plan = combine(args.output.resolve(), args.patches, args.revision, args.salvage, args.base_patch)
    for entry in plan["inputs"]:
        print(entry["path"])
        for name, action in entry["actions"].items():
            print("  ", "CONFLICT · dropped incoming file" if action == "conflict" else action, name)
    print(len(plan["parts"]), "parts · verified source", plan["source"])
    print("Review and test the combined result. Parts may depend on each other.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Combination failed. {exc}")
