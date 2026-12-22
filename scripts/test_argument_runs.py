"""Run with python3 -B scripts/test_argument_runs.py."""

import itertools
import re
import runpy
import tempfile
import unittest
from pathlib import Path

module = runpy.run_path(str(Path(__file__).with_name('argument-runs.py')))
windows, runs, load = (module[k] for k in ('windows', 'runs', 'load'))


class ArgumentRuns(unittest.TestCase):
    def test_exact_against_explicit_runs(self):
        # An uppercase step followed by a lowercase fallback cannot bridge a run.
        samples = [(''.join(seq), n + 1)
                   for n, seq in enumerate(itertools.product('ABC.a', repeat=5))]
        table = windows(samples)
        for shapes in ('A', 'BC', 'ABC'):
            for same in (False, True):
                pattern = '|'.join(c + '+' for c in shapes) if same else f'[{shapes}]+'
                for width in range(1, 7):
                    expected = [(len(hit), n) for seq, n in samples
                                for hit in re.findall(pattern, seq) if len(hit) >= width]
                    self.assertEqual((sum(n for _, n in expected), sum(k*n for k, n in expected)),
                                     runs(table, shapes, width, same))

    def test_never_crosses_groups(self):
        table = windows([('D', 2), ('DD', 3), ('DDD', 1)])
        self.assertEqual((4, 9), runs(table, 'D', 2))
        self.assertEqual((1, 3), runs(table, 'D', 3))
        self.assertEqual((0, 0), runs(table, 'D', 4))

    def test_prefix_and_whole_stop_at_fallback(self):
        samples = [('DA.BB', 5), ('DAA', 3), ('aDD', 2)]
        for scope, expected in [('anywhere', (15, 33)), ('prefix', (8, 19)), ('whole', (3, 9))]:
            table = windows(samples, scope)
            self.assertEqual(expected, runs(table, 'ABD', 2, scope=scope))
        self.assertEqual((0, 0), runs(windows(samples, 'prefix'), 'ABD', 2, True, 'prefix'))

    def test_restart_excludes_entire_first_run(self):
        import csv
        samples = [('DDD.EE', 5), ('DEAD', 3), ('aDD', 2), ('DDDEEE', 1)]
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'data.csv'
            all_runs, leading = windows(samples), windows(samples, 'prefix')
            with path.open('w', newline='') as f:
                writer = csv.writer(f)
                writer.writerow(['sample', 'width', 'shapes', 'anywhere', 'prefix'])
                for key, count in all_runs.items():
                    writer.writerow(['test', *key, count, leading[key]])
            total, later = module['query'](path, 'test', 'later')
            self.assertEqual(54, total)
            self.assertEqual((7, 14), later('DE', 2, False))
            self.assertEqual((8, 17), later('DE', 2, True))
            self.assertEqual((0, 0), later('DE', 3, False))

    def test_invalid_data(self):
        with self.assertRaises(ValueError):
            windows([('Z', 2)])
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'data.csv'
            path.write_text('sample,width,shapes,anywhere\n25k,0,-,7\n25k,1,A,1\n25k,1,A,2\n')
            with self.assertRaises(ValueError):
                load(path, '25k')
            with self.assertRaises(ValueError):
                load(path, '100k')

    def test_frozen_samples(self):
        for sample, total, passed, pairs in [('25k', 2586171, 1985633, 1144730),
                                             ('100k', 13992151, 10509824, 5993863)]:
            table = load(module['DATA'], sample)
            self.assertEqual(total, table[0, '-'])
            self.assertEqual((passed - pairs, passed), runs(table, 'ABCDEF', 1))
            # The number of starts at k matches the count lost going to k+1, divided by k.
            for k in range(1, 33):
                starts, steps = runs(table, 'ABCDEF', k)
                longer, remaining = runs(table, 'ABCDEF', k + 1)
                self.assertEqual(steps - remaining, k * (starts - longer))


if __name__ == '__main__':
    unittest.main()
