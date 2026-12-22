#!/usr/bin/env python3
"""Compare two measured CLI builds on matching inputs, including page faults and peak RSS."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import runpy
import shutil
import statistics
import subprocess
import tempfile
import time

cold = runpy.run_path(str(Path(__file__).with_name('cold-replay.py')))
meter = cold['meter']
ARMS = ('base', 'trial')
METRICS = ('rss_kib', 'cpu', 'wall', 'user', 'system', 'minor_faults', 'major_faults')


def compare(pairs):
    if not pairs:
        raise ValueError('No completed pairs')
    summary = {}
    for key in METRICS:
        values = [[pair[arm][key] for arm in ARMS] for pair in pairs]
        if any(not math.isfinite(x) or x < 0 for row in values for x in row):
            raise ValueError(f'Invalid {key} reading')
        # Short runs can consume zero system time. Never drop those pairs to form a ratio.
        deltas = [b - a for a, b in values]
        ratios = [100 * (b / a - 1) for a, b in values] if all(a for a, _ in values) else []
        summary[key] = dict(medians=list(map(statistics.median, zip(*values))),
                            paired_delta=statistics.median(deltas),
                            paired_pct=statistics.median(ratios) if ratios else None,
                            lower=sum(d < 0 for d in deltas), higher=sum(d > 0 for d in deltas),
                            pairs=len(pairs))
    return summary


def pick(folder, session, control):
    snap = cold['status']['snapshot'](folder.parent, folder.name, dict(control, path=str(session)))
    row = next((r for r in snap['rows'] if r['id'] == folder.name), None)
    if not row or row['settings']:
        raise ValueError(f'Expected verified runner without overrides at {folder}. {snap["failed"]}')
    return row


def execute(folder, row, dest, data, counts, workers, cpus):
    dest.mkdir()
    with tempfile.TemporaryDirectory(dir=dest) as temp:
        binary = Path(temp)
        meter['restore'](folder, binary, row)
        shutil.copyfile(binary / 'Meter.runtimeconfig.json', binary / 'diesis.runtimeconfig.json')
        env = {k: v for k, v in os.environ.items() if not k.upper().startswith(('DIESIS_', 'COMPLUS_', 'DOTNET_'))}
        env.update(DOTNET_PROCESSOR_COUNT='8', TMPDIR=temp, LC_ALL='C')
        cmd = (['taskset', '-c', cpus] if cpus else []) + [
            '/usr/bin/time', '-o', dest / 'time', '-f', '%U %S %M %R %F',
            'dotnet', binary / 'diesis.dll', '--arena-export', data, '--jobs', str(workers)]
        with (dest / 'stdout').open('x') as out, (dest / 'stderr').open('x') as err:
            start = time.monotonic_ns()
            subprocess.run(cmd, cwd=dest, env=env, stdout=out, stderr=err, check=True)
            end = time.monotonic_ns()
    fuel = cold['check']((dest / 'stdout').read_text(), counts, workers)
    user, system, rss, minor, major = (dest / 'time').read_text().split()
    return dict(start_ns=start, end_ns=end, wall=(end-start)/1e9, user=float(user), system=float(system),
                cpu=float(user)+float(system), rss_kib=int(rss), minor_faults=int(minor), major_faults=int(major),
                runner=row['runner'], fuel=fuel)


def identity(path):
    s = path.stat()
    return s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns


def run(args):
    folders = dict(zip(ARMS, (args.base, args.trial)))
    if args.pairs < 1 or any(args.output.is_relative_to(p) for p in
                            [args.session, meter['trace']['ROOT'], *(p.parent for p in folders.values())]):
        raise ValueError('Use positive pairs and fresh output outside the checkout, batches and session')
    control = meter['batch']['control'](args.session)
    rows = {k: pick(p, args.session, control) for k, p in folders.items()}
    if rows['base']['runner'] == rows['trial']['runner']:
        raise ValueError('Expected two distinct runners')
    if bool(args.input) != bool(args.counts) or bool(args.input) != bool(args.sha256):
        raise ValueError('Provide input, SHA-256 and counts together')
    data = args.input or args.session / 'sample.ndjson'
    counts = args.counts or control['counts']
    initial = identity(data)
    with data.open('rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    if digest != (args.sha256 or control['input']):
        raise ValueError('Unexpected input digest')
    args.output.mkdir(mode=0o700)
    cpus = args.cpus or [None]
    plan = dict(input=str(data), sha256=digest, counts=counts, runners=rows, workers=args.workers,
                processors=8, pairs=args.pairs, together=args.together, cpus=cpus,
                runtime=subprocess.check_output(['dotnet', '--list-runtimes'], text=True).splitlines())
    (args.output / 'plan.json').write_text(json.dumps(plan, indent=2))
    pairs = []
    for i in range(args.pairs):
        if identity(data) != initial:
            raise ValueError('Input changed before replay')
        affinity = cpus[i % len(cpus)]
        order = ARMS if (i // len(cpus)) % 2 == 0 else ARMS[::-1]
        with ThreadPoolExecutor(max_workers=2 if args.together else 1) as pool:
            jobs = {k: pool.submit(execute, folders[k], rows[k], args.output / f'{i+1}-{k}',
                                   data, counts, args.workers, affinity) for k in order}
            pair = {k: job.result() for k, job in jobs.items()}
        if identity(data) != initial:
            raise ValueError('Input changed during replay')
        if args.together and max(r['start_ns'] for r in pair.values()) >= min(r['end_ns'] for r in pair.values()):
            raise ValueError('Processes did not overlap')
        pairs.append(pair)
        summary = compare(pairs)
        with (args.output / 'pairs.jsonl').open('a') as stream:
            print(json.dumps(dict(iteration=i+1, cpus=affinity, **pair)), file=stream)
        print(f'Pair {i+1} ' + ' '.join(f"{k} {pair[k]['rss_kib']/1024:.0f} MiB {pair[k]['cpu']:.2f}s CPU"
                                        for k in ARMS), flush=True)
    if meter['batch']['control'](args.session) != control:
        raise ValueError('Session changed during replay')
    (args.output / 'comparison.json').write_text(json.dumps(summary, indent=2))
    for key, result in summary.items():
        change = result['paired_pct']
        display = f'{change:+.3f}%' if change is not None else f"{result['paired_delta']:+.3f} absolute"
        print(f"{key} {display} paired median, lower in {result['lower']}/{args.pairs}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('session', 'base', 'trial', 'output'):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument('--input', type=lambda s: Path(s).resolve())
    parser.add_argument('--sha256')
    parser.add_argument('--counts', nargs=4, type=int, metavar=('CHECKED', 'ASSUMED', 'FAILED', 'BUDGET'))
    parser.add_argument('--workers', type=int, choices=(1, 8), default=8)
    parser.add_argument('--pairs', type=int, default=4)
    parser.add_argument('--together', action='store_true', help='Run both arms concurrently to share host load')
    parser.add_argument('--cpus', action='append', help='taskset CPU list, repeat to rotate across nodes')
    args = parser.parse_args()
    try:
        with (args.session / 'lock').open() as lock:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
            run(args)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
