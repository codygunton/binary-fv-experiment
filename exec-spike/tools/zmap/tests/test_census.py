"""Census (plan stage S18): parsing of the `zesu-census` and `census_diag` output, selection."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from zmap import census  # noqa: E402


class CensusParse(unittest.TestCase):
    def test_parse_run(self):
        lines = ['{"fn":1,"instr":3,"cuts":2,"frame":16,"fp":null}',
                 '{"progress":4,"paths":131072,"cut_paths":7,"ms":5}',
                 '{"cut":4,"leaves":2,"exact":1,"at":1,"call":1,"callInd":0,"ret":0,'
                 '"jumpInd":0,"havoc":1,"outside":0,"fuel":0,"stuck":0,"unreachable":0,'
                 '"max_steps":9,"conds":2,"obligs":0,"ms":3}',
                 'noise']
        head, cuts, last, done = census.parse_run(lines)
        self.assertEqual(head['frame'], 16)
        self.assertEqual([c['cut'] for c in cuts], [4])
        self.assertIs(last, cuts[0])
        self.assertIsNone(done)

    def test_residual(self):
        ok = {'ok': True, 'residual': ''}
        self.assertEqual(census.residual(ok), ('auto', ''))
        r = {'ok': False, 'residual': '1 goal; head @Vc.LeafGoal; class cut ZesuExec.Sym.Env.WF'}
        self.assertEqual(census.residual(r), ('cut', 'ZesuExec.Sym.Env.WF'))
        r = {'ok': False, 'residual': 'class timeout heartbeats; (deterministic) timeout'}
        self.assertEqual(census.residual(r), ('timeout', 'heartbeats'))
        r = {'ok': False, 'residual': '1 goal; head @Vc.LeafGoal; class exit'}
        self.assertEqual(census.residual(r), ('exit', ''))

    def test_census_fns_skips_form_blockers(self):
        m = {'functions': [
            {'id': 'a', 'set': 'target', 'blockers': []},
            {'id': 'b', 'set': 'target', 'blockers': [{'kind': 'unsupported-form'}]},
            {'id': 'c', 'set': 'target', 'blockers': [{'kind': 'indirect-call-unresolved'}]},
            {'id': 'd', 'set': 'other', 'blockers': []}]}
        run, skipped = census.census_fns(m)
        self.assertEqual([f['id'] for f in run], ['a', 'c'])
        self.assertEqual([(f['id'], k) for f, k in skipped], [('b', ['unsupported-form'])])

    def test_direct_calls(self):
        f = {'calls': [{'ret': 8, 'targets': ['f_80000010']}, {'ret': 12, 'targets': []},
                       {'ret': 16, 'targets': ['f_1', 'f_2']}]}
        self.assertEqual(census.direct_calls(f), f'(8, {0x80000010})')


if __name__ == '__main__':
    unittest.main()
