"""Contracts for paired native CLI measurements."""

import contextlib
import hashlib
import io
import json
from pathlib import Path
import runpy
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

tool = runpy.run_path(str(Path(__file__).with_name('resource-replay.py')))


def reading(n):
    return {key: n for key in tool['METRICS']}


class ResourceReplayTests(unittest.TestCase):
    def test_ratios_are_formed_within_each_pair(self):
        pairs = [dict(base=reading(a), trial=reading(b)) for a, b in [(10, 8), (100, 102), (120, 90)]]
        summary = tool['compare'](pairs)['rss_kib']
        self.assertEqual(summary['medians'], [100, 90])
        self.assertAlmostEqual(summary['paired_pct'], -20)
        self.assertEqual((summary['higher'], summary['lower']), (1, 2))

    def test_zero_denominator_keeps_all_pairs_and_reports_absolute_difference(self):
        pairs = [dict(base=reading(a), trial=reading(b)) for a, b in [(0, 4), (4, 2)]]
        summary = tool['compare'](pairs)['major_faults']
        self.assertIsNone(summary['paired_pct'])
        self.assertEqual(summary['paired_delta'], 1)
        self.assertEqual(summary['pairs'], 2)

    def test_rejects_invalid_metrics(self):
        for n in (float('nan'), -1, float('inf')):
            with self.assertRaises(ValueError):
                tool['compare']([dict(base=reading(1), trial=reading(n))])
        with self.assertRaises(ValueError):
            tool['compare']([])

    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        root = Path(scratch.name)
        self.args = SimpleNamespace(session=root / 'session', base=root / 'a/001', trial=root / 'b/002',
                                    output=root / 'results', pairs=2, workers=8, cpus=['4,5'], together=False,
                                    input=root / 'input', counts=[2500, 4, 0, 0], sha256=hashlib.sha256(b'x').hexdigest())
        self.args.input.write_bytes(b'x')
        self.calls = []
        for mock in (patch.dict(tool['meter']['batch'], control=lambda p: {}),
                     patch.dict(tool['cold']['status'], snapshot=self.snapshot),
                     patch.dict(tool['meter'], restore=self.restore),
                     patch('subprocess.check_output', return_value='runtime'), patch('subprocess.run', self.process),
                     patch.dict('os.environ', {'DIESIS_FORK_RUN_TERMS': '1', 'DOTNET_TieredPGO': '0'}),
                     contextlib.redirect_stdout(io.StringIO())):
            mock.__enter__()
            self.addCleanup(mock.__exit__, None, None, None)

    def snapshot(self, folder, key, session):
        return dict(rows=[dict(id=key, runner=key, settings={})], failed={})

    def restore(self, folder, dest, row):
        self.calls.append(folder.name)
        (dest / 'Meter.runtimeconfig.json').write_text('runtime')

    def process(self, cmd, cwd, env, stdout, stderr, check):
        self.assertEqual(cmd[:3], ['taskset', '-c', '4,5'])
        self.assertEqual(cmd[-4:], ['--arena-export', self.args.input, '--jobs', '8'])
        self.assertNotIn('DIESIS_FORK_RUN_TERMS', env)
        self.assertNotIn('DOTNET_TieredPGO', env)
        self.assertEqual(cmd[-5].with_name('diesis.runtimeconfig.json').read_text(), 'runtime')
        (cwd / 'time').write_text('0.6 0.4 4000 300 0')
        stdout.write('  checking on 8 threads;\nChecked   2,500\nAssumed   4\nFailed   0\nBudget   0\n'
                     '  WORK: fuel burned 80\nVERDICT   accepted: every declaration was checked\n')

    def test_cross_batch_runs_reverse_order_and_remove_scratch(self):
        tool['run'](self.args)
        self.assertEqual(self.calls, ['001', '002', '002', '001'])
        pairs = [json.loads(line) for line in (self.args.output / 'pairs.jsonl').read_text().splitlines()]
        self.assertEqual([p['trial']['cpu'] for p in pairs], [1, 1])
        self.assertEqual(pairs[0]['base']['minor_faults'], 300)
        self.assertEqual(pairs[0]['trial']['runner'], '002')
        self.assertFalse(list(self.args.output.glob('*-*/tmp*')))

    def test_rejects_mismatched_or_incomplete_provenance(self):
        for digest in ('bad', None):
            self.args.sha256 = digest
            with self.assertRaises(ValueError):
                tool['run'](self.args)
        self.assertEqual(self.calls, [])

    def test_refuses_duplicate_binary_and_overridden_runner(self):
        self.args.trial = self.args.base
        with self.assertRaisesRegex(ValueError, 'distinct'):
            tool['run'](self.args)
        with patch.dict(tool['cold']['status'], snapshot=lambda *a: dict(
                rows=[dict(id='001', settings={'x': 1})], failed={})):
            with self.assertRaisesRegex(ValueError, 'overrides'):
                tool['run'](self.args)

    def test_failed_or_changed_input_never_publishes_a_comparison(self):
        def mutate(*args, **kwargs):
            self.process(*args, **kwargs)
            self.args.input.write_bytes(b'changed')
        with patch('subprocess.run', mutate), self.assertRaisesRegex(ValueError, 'changed'):
            tool['run'](self.args)
        self.assertFalse((self.args.output / 'comparison.json').exists())

    def test_wrong_counts_fail_before_recording_a_pair(self):
        self.args.counts[0] += 1
        with self.assertRaisesRegex(ValueError, 'Checked'):
            tool['run'](self.args)
        self.assertFalse((self.args.output / 'pairs.jsonl').exists())


if __name__ == '__main__':
    unittest.main()
