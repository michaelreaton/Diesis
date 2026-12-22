"""Price a guarded binder loop using recorded runs. No compiler or checker required.

A/B/C encode a variable checked against a register, flat application or sort.
D/E/F encode the same domains for an application. Uppercase means the outer
matcher passed and any demanded value was available. Other steps break runs.
"""

import argparse
import csv
import itertools
import math
from collections import Counter
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'docs' / 'argument-runs.csv'
SHAPES = 'ABCDEF'


def windows(sequences, scope='anywhere'):
    """Compress a stream of (sequence, frequency) into sufficient statistics."""
    table = Counter()
    for seq, n in sequences:
        if not seq or n <= 0 or set(seq) - set(SHAPES + SHAPES.lower() + '.'):
            raise ValueError('Invalid argument sequence')
        table[0, '-'] += len(seq) * n
        for start in range(len(seq) if scope == 'anywhere' else 1):
            seen = set()
            for end in range(start, len(seq)):
                if seq[end] not in SHAPES:
                    break
                seen.add(seq[end])
                if scope != 'whole' or end + 1 == len(seq):
                    table[end - start + 1, ''.join(sorted(seen))] += n
    return table


def runs(table, shapes, width, same=False, scope='anywhere'):
    """Return the number of maximal qualifying runs and the steps in them."""
    if width < 1 or not shapes or set(shapes) - set(SHAPES):
        raise ValueError('Expected positive width and known shapes')
    counts = Counter()
    for (size, kinds), count in table.items():
        if size and (not same or len(kinds) == 1) and set(kinds) <= set(shapes):
            counts[size] += count
    if scope == 'prefix':
        starts = counts[width]
        covered = width * starts + sum(n for k, n in counts.items() if k > width)
    elif scope == 'whole':
        starts = sum(n for k, n in counts.items() if k >= width)
        covered = sum(k*n for k, n in counts.items() if k >= width)
    else:
        # A run of length L >= k has L-k+1 windows of width k, L-k of width k+1.
        starts = counts[width] - counts[width + 1]
        covered = counts[width] + (width - 1) * starts
    if not 0 <= starts * width <= covered <= table[0, '-']:
        raise ValueError('Inconsistent window histogram')
    return starts, covered


def load(path, sample, scope='anywhere'):
    table = {}
    with path.open(newline='') as stream:
        for row in csv.DictReader(stream):
            if row['sample'] != sample:
                continue
            key = size, kinds = int(row['width']), row['shapes']
            count = int(row[scope])
            valid = (size >= len(kinds) > 0 and set(kinds) <= set(SHAPES)
                     and ''.join(sorted(set(kinds))) == kinds)
            anywhere = int(row['anywhere'])
            if (key in table or not 0 <= count <= anywhere or anywhere <= 0
                    or (key != (0, '-') and not valid)):
                raise ValueError(f'Bad window row for {key}')
            table[key] = count
    if (0, '-') not in table:
        raise ValueError(f'No argument total for {sample}')
    return table


def query(path, sample, scope):
    """Prepare each histogram once for a sweep, including the cost of restarting."""
    table = load(path, sample, 'anywhere' if scope == 'later' else scope)
    prefix = load(path, sample, 'prefix') if scope == 'later' else None

    def evaluate(shapes, width, same):
        if prefix is None:
            return runs(table, shapes, width, same, scope)
        # Subtract complete leading runs. A leading run may contain many windows.
        starts, steps = runs(table, shapes, width, same)
        leading, first_steps = runs(prefix, shapes, width, same, 'prefix')
        extra = starts - leading, steps - first_steps
        if not 0 <= extra[0] * width <= extra[1]:
            raise ValueError('Inconsistent prefix and total counts')
        return extra

    return table[0, '-'], evaluate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sample', choices=['25k', '100k'], default='100k')
    parser.add_argument('--shapes', default=SHAPES, help='Subset of ABCDEF')
    parser.add_argument('--scope', choices=['anywhere', 'prefix', 'whole', 'later'],
                        default='anywhere', help='All runs, leading runs, complete groups, '
                        'or just the additional runs that require restarting')
    parser.add_argument('--same', action='store_true', help='Break on any change of shape')
    parser.add_argument('--width', type=int, default=2, help='Minimum run length')
    parser.add_argument('--sweep', action='store_true', help='Try every nonempty subset of --shapes')
    parser.add_argument('--goal', type=float, default=1, help='Percent of R26 guest instructions')
    parser.add_argument('--guard', type=float, default=0, help='Extra instructions per checked argument')
    parser.add_argument('--setup', type=float, default=0, help='Extra instructions per qualifying run')
    args = parser.parse_args()
    if not 0 < args.goal <= 100 or not all(0 <= x < math.inf for x in (args.guard, args.setup)):
        parser.error('Expected positive goal up to 100 and finite nonnegative costs')
    if args.width < 1 or not args.shapes or set(args.shapes) - set(SHAPES):
        parser.error('Expected positive width and a nonempty subset of ABCDEF')
    total, evaluate = query(DATA, args.sample, args.scope)
    baseline = {'25k': 4_587_927_042, '100k': 25_140_436_098}[args.sample]
    goal = baseline * args.goal / 100 + total * args.guard
    shapes = ''.join(sorted(set(args.shapes)))
    sizes = range(1, len(shapes) + 1) if args.sweep else [len(shapes)]
    print('shapes,runs,steps,coverage_pct,required_instructions_per_step')
    for size in sizes:
        for subset in itertools.combinations(shapes, size):
            starts, steps = evaluate(subset, args.width, args.same)
            required = (goal + args.setup * starts) / steps if steps else None
            price = f'{required:.3f}' if required is not None else 'unreachable'
            print(f"{''.join(subset)},{starts},{steps},{100 * steps / total:.3f},{price}")


if __name__ == '__main__':
    main()
