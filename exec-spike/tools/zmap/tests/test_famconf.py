"""Family configuration from variable locations (plan S27) and open-item goal packs."""
import json
import os
import sys
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PACKAGE = os.path.dirname(TOOLS)
sys.path.insert(0, TOOLS)

from zmap import famconf, pack  # noqa: E402

SPEC = os.path.join(PACKAGE, 'ZesuExec', 'Fn', 'MergeInPlace', 'C10916', 'famconf.json')


def table():
    """A two-variable table: `mid` in a frame slot, `curr` in a register, `i` unmapped."""
    return {'name': 'sort.block.mergeInPlace__anon_1', 'frame_base': 8,
            'frames': [{'parent': None, 'short': 'mergeInPlace__anon_1'},
                       {'parent': 0, 'short': 'binaryFirst__anon_2'}],
            'scopes': [[[0, 100]]],
            'vars': [{'frame': 0, 'scope': 0, 'name': 'mid', 'locs': [[None, None, 'mem', '[s0-0xc8]',
                                                                       [['mem', None, 8, -200]]]]},
                     {'frame': 1, 'scope': 0, 'name': 'curr', 'locs': [[0, 50, 'reg', 't6',
                                                                        [['reg', None, 31, None]]]]},
                     {'frame': 1, 'scope': 0, 'name': 'i', 'locs': [[0, 50, 'reg', 'a0',
                                                                     [['reg', None, 10, None]]]]}]}


class TestFamconf(unittest.TestCase):
    def test_proposals(self):
        regs, slots, unmapped, used = famconf.proposals(
            table(), 10, 272, famconf.VOCAB['sort.block.mergeInPlace'])
        self.assertEqual([(r[0], r[1]) for r in regs], [(31, 'w curr')])
        self.assertEqual([(s[0], s[1]) for s in slots], [(0x48, 'w mid')])
        self.assertEqual(len(unmapped), 1)
        self.assertEqual(used, set())

    def test_phase_term_and_scope(self):
        regs, _, _, used = famconf.proposals(
            table(), 10, 272, famconf.VOCAB['sort.block.mergeInPlace'],
            {'mergeInPlace/binaryFirst.curr+0': 'w (curr + 1)'})
        self.assertEqual(regs[0][1], 'w (curr + 1)')
        self.assertEqual(used, {'mergeInPlace/binaryFirst.curr+0'})
        regs, slots, _, _ = famconf.proposals(
            table(), 60, 272, famconf.VOCAB['sort.block.mergeInPlace'])
        self.assertEqual(regs, [])
        self.assertEqual(len(slots), 1)

    def test_generated_file_is_current(self):
        spec = famconf.load_spec(SPEC)
        t = famconf.varloc.load(PACKAGE, spec['fn'])
        text, rep = famconf.build(spec, t)
        with open(os.path.join(os.path.dirname(SPEC), 'Gen.lean')) as fh:
            self.assertEqual(fh.read(), text)
        self.assertEqual(rep['generated'], rep['kept'] + rep['dropped'])


class TestOpenItems(unittest.TestCase):
    def test_open_statement_and_materialize(self):
        it = {'kind': 'leaf', 'plan': 'ZesuExec.Fn.X.C1.R1', 'pc': 0x80001000, 'off': 0x1000,
              'cut_index': 3, 'leaf': 2, 'file': 'ZesuExec/Fn/MergeInPlace/C10916/Leaves.lean',
              'open': True}
        self.assertEqual(pack.open_statement(it),
                         'theorem R1.leaf_1000_2 : LeafGoal R1.plan R1.plan.cuts[3]! '
                         '(R1.plan.leaves (addr% R1 + 0x1000))[2]! := by')
        pack.materialize(it)
        lines = pack.read_lines(it['file'])
        self.assertTrue(lines[it['lines'][0] - 1].startswith('theorem R1.leaf_1000_2'))
        pack.VIRTUAL.clear()

    def test_replay_items_exclude_open(self):
        st = {'functions': [{'id': 'f_1', 'fn': 'ZesuExec.Fn.X.C1.R1', 'entry': 1, 'cuts': [
            {'pc': 1, 'cut_lemma': 'open', 'residual': '1 goal; head @CutOK', 'leaves': []}]}]}
        self.assertEqual(pack.items(st), [])
        self.assertEqual(len(pack.items(st, with_open=True)), 1)

    def test_open_nonvacuity(self):
        st = {'functions': [{'id': 'f_8004218c', 'fn': 'F0', 'entry': 1, 'cuts': [],
                             'nonvacuity': None, 'names': {'spec': 'ZesuExec.Fn.F0.f0_spec'}}]}
        self.assertEqual(pack.items(st), [])
        it = pack.resolve(pack.items(st, with_open=True), 'F0', 'pre_nonvacuous')
        self.assertEqual((it['kind'], it['name'], it['file']),
                         ('nonvacuity', 'ZesuExec.Fn.F0.pre_nonvacuous', 'ZesuExec/Fn/F0/Final.lean'))
        lines = pack.read_lines(it['file'])
        self.assertEqual(lines[it['lines'][0] - 1], 'theorem pre_nonvacuous : ∃ m, Pre m := by')
        self.assertEqual(lines[it['lines'][1] - 1:it['lines'][1] + 2], ['  skip', '', 'end ZesuExec.Fn.F0'])
        pack.VIRTUAL.clear()


if __name__ == '__main__':
    unittest.main()
