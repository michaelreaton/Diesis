#!/usr/bin/env python3
"""Rebase independent, trusted patches onto a source snapshot without editing the checkout."""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
history = runpy.run_path(str(HERE / "kernel-history.py"))["history"]
combine = runpy.run_path(str(HERE / "combine-batch.py"))
trace = combine["trace"]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def v5_lines(raw):
    """Triage only. Recognize the kernel's simple guards, leave other conditions unknown."""
    active, stack, lines = True, [], []
    for line in raw.splitlines():
        directive = line.strip()
        if not directive.startswith(b"#"):
            if active:
                lines.append(line)
            continue
        if directive.startswith((b"#if ", b"#elif ")):
            kind, condition = directive.split(None, 1)
            if not re.fullmatch(rb"!?DIESIS_(?:GRAPH|V[2-5])(?: && !?DIESIS_(?:GRAPH|V[2-5]))*", condition):
                return None
            enabled = b"!" not in condition  # V5 also defines GRAPH and V2 through V4.
            if kind == b"#if":
                stack.append((active, enabled))
                active = active and enabled
            elif stack and stack[-1][1] is not None:
                parent, taken = stack[-1]
                stack[-1] = parent, taken or enabled
                active = parent and not taken and enabled
            else:
                return None
        elif directive == b"#else" and stack and stack[-1][1] is not None:
            parent, taken = stack[-1]
            stack[-1] = parent, None
            active = parent and not taken
        elif directive == b"#endif" and stack:
            active, _ = stack.pop()
        else:
            return None
    return None if stack else lines


def v5_hint(before, after):
    a, b = v5_lines(before), v5_lines(after)
    if a is None or b is None:
        return "unknown"
    return "same" if a == b else "changed"


def survey(source, changes):
    """Find reviewable fragments even when the rest of a patch is obsolete.

    This is a read-only index, never a set of automatically applicable patches.
    Only consider ordinary, same-path C# edits with complete LF-delimited hunks.
    """
    files = {str(path): data for path, (data, _) in combine["files"](source).items()
             if path.suffix == ".cs"}
    # A leading newline lets find() match the first line and interior
    # lines identically without matching suffixes of more-indented lines.
    padded = {k: b"\n" + v for k, v in files.items()}
    active = {k: v5_lines(v) for k, v in files.items()}
    header = re.compile(rb"^--- a/(src/[^\t\n]+\.cs)(?:\t[^\n]*)?\n"
                        rb"\+\+\+ b/\1(?:\t[^\n]*)?\n", re.M)
    location = re.compile(rb"@@ -\d+(?:,(\d+))? \+\d+(?:,(\d+))? @@[^\n]*\n")
    stats = Counter()
    fragments, trials = {}, []
    for key, (raw, origins) in changes.items():
        if sha(raw) != key:
            raise ValueError("Changed input patch")
        matches = []
        for section in re.split(rb"(?m)(?=^--- |^diff )", raw):
            file = header.match(section)
            if not file:
                continue
            path = os.fsdecode(file[1])
            if path not in files:
                stats["missing_file"] += 1
                continue
            current = files[path]
            for part in re.split(rb"(?m)(?=^@@ )", section)[1:]:
                hunk = location.match(part)
                if not hunk or not part.endswith(b"\n"):
                    stats["unsupported"] += 1
                    continue
                lines = part[hunk.end():-1].split(b"\n")
                before = b"".join(x[1:] + b"\n" for x in lines if x[:1] in (b" ", b"-"))
                after = b"".join(x[1:] + b"\n" for x in lines if x[:1] in (b" ", b"+"))
                if (not before or before == after or any(x[:1] not in (b" ", b"-", b"+") for x in lines)
                        or before.count(b"\n") != int(hunk[1] or 1) or after.count(b"\n") != int(hunk[2] or 1)):
                    stats["unsupported"] += 1
                    continue
                search = b"\n" + before
                start = padded[path].find(search)
                if start < 0:
                    stats["unmatched"] += 1
                    continue
                if padded[path].find(search, start + 1) >= 0:
                    stats["ambiguous"] += 1
                    continue
                identity = sha(file[1] + b"\0" + before + b"\0" + after)
                if identity not in fragments:
                    updated = current[:start] + after + current[start + len(before):]
                    a = active[path]
                    b = v5_lines(updated) if a is not None else None
                    hint = "unknown" if b is None else "same" if a == b else "changed"
                    fragments[identity] = dict(path=path, line=1 + current.count(b"\n", 0, start),
                                               v5=hint,
                                               body=part[hunk.end():].decode(errors="replace"))
                matches.append(identity)
                stats["matched"] += 1
        trials.append(dict(sha256=key, origins=origins, fragments=matches))
    return dict(source=trace["fingerprint"](source), states=dict(stats), trials=trials, fragments=fragments)


def recover(source, output, changes, repository):
    """Each attempt starts at the exact same index. Never export part of a failed merge."""
    if output.resolve().is_relative_to(source.resolve()) or output.resolve().is_relative_to(trace["ROOT"]):
        raise ValueError("Use fresh output outside the checkout and source")
    objects = subprocess.check_output(["git", "rev-parse", "--path-format=absolute", "--git-path", "objects"],
                                      cwd=repository, text=True).strip()
    fmt = subprocess.check_output(["git", "rev-parse", "--show-object-format"], cwd=repository, text=True).strip()
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, LC_ALL="C")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name in ("src", "Directory.Build.props", ".editorconfig", "global.json"):
            path = source / name
            if path.is_symlink():
                raise ValueError(f"Unexpected symlink {path}")
            if name == "src":
                shutil.copytree(path, root / name, symlinks=True)
            elif path.is_file():
                shutil.copyfile(path, root / name)
        combine["files"](root)
        result = dict(source=trace["fingerprint"](root), trials=[])

        def git(*args, raw=None, check=True):
            return subprocess.run(["git", *args], cwd=root, env=env, input=raw, capture_output=True, check=check)

        git("init", "-q", "--template=", "--object-format=" + fmt)
        env["GIT_ALTERNATE_OBJECT_DIRECTORIES"] = objects
        git("add", "-f", ".")
        tree = git("write-tree").stdout.strip().decode()
        index = root / ".git/index"
        initial = index.read_bytes()
        output.mkdir(mode=0o700)

        def attempt(raw):
            index.write_bytes(initial)
            direct = git("apply", "--cached", "-", raw=raw, check=False)
            if direct.returncode:
                index.write_bytes(initial)
                merge = git("apply", "--cached", "--3way", "-", raw=raw, check=False)
                if merge.returncode:
                    paths = git("diff", "--cached", "--diff-filter=U", "--name-only", "-z", tree).stdout
                    return dict(state="conflict" if paths else "unresolved",
                                conflicts=[os.fsdecode(p) for p in paths.split(b"\0") if p],
                                detail=merge.stderr.decode(errors="replace"))
            target = git("write-tree").stdout.strip().decode()
            if target == tree:
                return dict(state="unchanged")
            delta = git("diff", "--cached", "--no-renames", "--binary", "--full-index", tree).stdout
            names = git("diff", "--cached", "--no-renames", "--name-only", "-z", tree).stdout
            paths = [os.fsdecode(p) for p in names.split(b"\0") if p]
            if (not paths or any(not p.startswith("src/") and p not in
                    {"global.json", "Directory.Build.props", ".editorconfig"} for p in paths)
                    or re.search(rb"^(?:old mode|new mode|new file mode (?!100644)|GIT binary patch)", delta, re.M)):
                return dict(state="unsupported", paths=paths)
            # Check the same plain application that campaign.py uses, then
            # independently check that it reconstructs the merged Git tree.
            git("apply", "--no-index", "--check", "-", raw=delta)
            index.write_bytes(initial)
            git("apply", "--cached", "-", raw=delta)
            if git("write-tree").stdout.strip().decode() != target:
                raise ValueError("Recovered patch changed on replay")
            filename = sha(delta) + ".diff"
            if not (output / filename).exists():
                (output / filename).write_bytes(delta)
            hints = {}
            for path in paths:
                old = root / path
                if path.endswith(".cs") and old.is_file() and not old.is_symlink():
                    new = git("show", ":" + path, check=False)
                    if not new.returncode:
                        hints[path] = v5_hint(old.read_bytes(), new.stdout)
                        continue
                hints[path] = "unknown"
            return dict(state="recovered" if direct.returncode else "direct", paths=paths, patch=filename,
                        tree=target, v5_lines=hints)

        for key, (raw, origins) in changes.items():
            if sha(raw) != key:
                raise ValueError("Changed input patch")
            row = dict(sha256=key, origins=origins, **attempt(raw))
            result["trials"].append(row)
        result["states"] = dict(Counter(r["state"] for r in result["trials"]))
        result["unique_outputs"] = len({r["patch"] for r in result["trials"] if "patch" in r})
        (output / "report.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, required=True, help="clean build inputs to target")
    parser.add_argument("--survey", action="store_true", help="index matching C# hunks for manual review only")
    parser.add_argument("--patch", type=Path, nargs="+", default=[])
    parser.add_argument("--plan", type=Path, action="append", default=[])
    parser.add_argument("--legacy", type=Path, nargs=2, metavar=("LEDGER", "ARCHIVE"))
    args = parser.parse_args()
    contents = {}
    records = history(args.plan, None, None, *(args.legacy or (None, None)), contents=contents)
    changes = {r["sha256"]: (contents[r["sha256"]], r["observations"])
               for r in records["results"] if r["available"]}
    for path in args.patch:
        raw = path.read_bytes()
        changes.setdefault(sha(raw), (raw, []))[1].append(dict(origin=str(path.resolve())))
    if not changes:
        parser.error("Supply available --patch, --plan or --legacy inputs")
    if args.survey:
        if any(args.output.resolve().is_relative_to(p) for p in (args.source.resolve(), trace["ROOT"])):
            parser.error("Use fresh output outside the checkout and source")
        report = survey(args.source, changes)
        args.output.mkdir(mode=0o700)
        (args.output / "survey.json").write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
        print(report["states"], "·", len(report["fragments"]), "distinct fragments for review")
        return
    result = recover(args.source, args.output, changes, trace["ROOT"])
    print(result["states"], "·", result["unique_outputs"], "distinct patches ·",
          records["missing"] + records["distinct"] - len(contents), "missing archive entries")
    print("Review and test the output before use. A clean merge only verifies patch application.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Recovery failed. {exc}")
