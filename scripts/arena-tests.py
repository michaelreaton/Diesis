#!/usr/bin/env python3
"""Run every test the Lean Kernel Arena runs, and find out when it has new ones.

  arena-tests.py DATA sync                 fetch the published test list, find every test under DATA by its checksum,
                                           write DATA/current.json. Fails if a test is missing.
  arena-tests.py DATA run TREE MODE OUT    sync, then run every test through TREE/scripts/arena-check.sh with the
                                           builds in TREE/arena-bin. MODE is native (as in the Arena), managed (as on a processor
                                           that cannot run the native code) or steps0 (native, and several threads from the
                                           first step on). Fails on a missing test or a wrong verdict.

A test counts as held only if the SHA-256 of its file is the published one, so a changed test is found as well as a new
one. Tests in the Arena's repository that no published run has used yet count as missing. Files the Arena does not offer
for download, the large libraries among them, are built with its lka.py. List their folders in DATA/extra.txt, one a line."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import collections, fcntl, hashlib, json, os, subprocess, sys, tarfile, tempfile, time, urllib.request

SITE, REPO = "https://arena.lean-lang.org/", "https://github.com/leanprover/lean-kernel-arena"
SOURCES = ("tests", "tutorial", "renovation", "invalid-utf8", "templates")
STATUSES = {"accept": (0,), "reject": (1,), "either": (0, 1, 2)}
MODES = {"native": {}, "managed": {"DIESIS_ARENA_CPUINFO": "/dev/null"}, "steps0": {"DIESIS_FIRST_THREAD_STEPS": "0"}}


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def fetch(name, to):
    with urllib.request.urlopen(SITE + name, timeout=300) as response, to.open("xb") as file:
        while block := response.read(1 << 20):
            file.write(block)


def fetch_published(data):
    """The published results. The test archive is fetched only when they are not those of an earlier call."""
    (data / "fetched").mkdir(parents=True, exist_ok=True)
    now = Path(tempfile.mkdtemp(prefix=time.strftime("%Y%m%d-%H%M%S-"), dir=data / "fetched"))
    fetch("results.json", now / "results.json")
    text = (now / "results.json").read_bytes()
    earlier = [p for p in (data / "fetched").glob("*/results.json") if p.parent != now and (p.parent / "files").is_dir()]
    if not any(p.read_bytes() == text for p in earlier):
        fetch("lean-arena-tests.tar.gz", now / "tests.tar.gz")
        with tarfile.open(now / "tests.tar.gz") as archive:
            archive.extractall(now / "unpacking", filter="data")
        (now / "unpacking").rename(now / "files")
    return json.loads(text)


def held_files(data):
    """Checksum to path. index.json keeps what tells a file from every other one, so that a large one is read once. The paths are whole ones, for programs that run in another folder."""
    index = data / "index.json"
    seen = {mark[0]: (sha, mark) for sha, mark in json.loads(index.read_text()).items()} if index.exists() else {}
    extra = (data / "extra.txt").read_text().splitlines() if (data / "extra.txt").exists() else []
    known = {}
    for folder in [data / "fetched", *(Path(line) for line in extra if line)]:
        for path in folder.resolve().rglob("*.ndjson"):
            stat = path.stat()
            mark = [str(path), stat.st_size, stat.st_mtime_ns, stat.st_ino, stat.st_ctime_ns]
            sha, old = seen.get(str(path), (None, None))
            known[sha if old == mark else digest(path)] = mark
    index.write_text(json.dumps(known))
    return {sha: mark[0] for sha, mark in known.items()}


def unpublished(data, revision):
    """Test sources that changed in the Arena's repository after the published run."""
    head = subprocess.check_output(["git", "ls-remote", REPO, "HEAD"], text=True).split()[0]
    if head == revision:
        return []
    clone = data / "repo"
    if not clone.exists():
        subprocess.run(["git", "clone", "-q", REPO, clone], check=True)
    subprocess.run(["git", "fetch", "-q", "origin"], cwd=clone, check=True)
    return subprocess.check_output(["git", "diff", "--name-status", revision, head, "--", *SOURCES], cwd=clone, text=True).splitlines()


def sync(data):
    data.mkdir(parents=True, exist_ok=True)
    with (data / "lock").open("w") as lock:  # two runs started together take turns
        fcntl.flock(lock, fcntl.LOCK_EX)
        results, current = fetch_published(data), data / "current.json"
        files = held_files(data)
        tests = [dict(name=t["name"], outcome=t["outcome"], sha256=t["sha256"], path=files.get(t["sha256"]), timeout=t.get("timeout")) for t in results["tests"]]
        before = {t["name"]: t["sha256"] for t in json.loads(current.read_text())["tests"]} if current.exists() else {}
        meta = results["meta"]
        found = dict(revision=meta["git_revision"], date=meta["timestamp"], tests=tests)
        current.write_text(json.dumps(found, indent=1))
        missing = [t["name"] for t in tests if not t["path"]]
        missing += [f"not in a published run yet: {line}" for line in unpublished(data, meta["git_revision"])]
    print(f"Arena run of {meta['timestamp']}: {len(tests)} tests,", dict(collections.Counter(t["outcome"] for t in tests)))
    for t in tests:
        if before.get(t["name"]) != t["sha256"]:
            print("CHANGED" if t["name"] in before else "NEW", t["name"], t["outcome"])
    for name in missing:
        print("MISSING", name)
    print(f"{len(missing)} NOT COVERED" if missing else "ALL HELD", meta["git_revision"][:8], flush=True)
    return dict(found, missing=missing)


def run(data, tree, mode, out):
    found = sync(data)
    tests, missing = found["tests"], found["missing"]
    out.mkdir(parents=True)
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith(("DIESIS_", "COMPLUS_", "DOTNET_"))}
    env.update(MODES[mode], DOTNET_PROCESSOR_COUNT="8", DIESIS_ARENA_BIN=str(tree / "arena-bin"))

    def one(test):
        began = time.monotonic()
        with (out / (test["name"].replace("/", "_") + ".out")).open("xb") as log:
            status = subprocess.run(["bash", tree / "scripts/arena-check.sh", test["path"]], env=env, stdout=log, stderr=subprocess.STDOUT).returncode
        row = dict(test, exit=status, good=status in STATUSES[test["outcome"]], seconds=round(time.monotonic() - began, 1))
        if not row["good"] or "/" not in test["name"]:
            print("ok   " if row["good"] else "WRONG", test["name"], "exit", status, row["seconds"], "s", flush=True)
        return row

    held = [t for t in tests if t["path"]]
    # The small files side by side. A library, whose name has no folder, takes eight threads of its own.
    with ThreadPoolExecutor(6) as pool:
        rows = list(pool.map(one, [t for t in held if "/" in t["name"]]))
    rows += [one(t) for t in held if "/" not in t["name"]]
    (out / "verdicts.json").write_text(json.dumps(rows, indent=1))
    wrong = [r["name"] for r in rows if not r["good"]]
    print(f"{len(rows) - len(wrong)} of {len(tests)} as expected, {len(wrong)} wrong, {len(missing)} not covered,", mode, flush=True)
    return not wrong and not missing


def main(args):
    if len(args) == 2 and args[1] == "sync":
        return 1 if sync(Path(args[0]).resolve())["missing"] else 0
    if len(args) == 5 and args[1] == "run" and args[3] in MODES:
        return 0 if run(Path(args[0]).resolve(), Path(args[2]).resolve(), args[3], Path(args[4]).resolve()) else 1
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
