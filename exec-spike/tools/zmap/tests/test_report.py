"""S21: `zmap report` gate measures, rendering and the GO.md splice (no Lean, no git)."""
import os
import sys
import unittest
from collections import Counter

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, TOOLS)

from zmap import report  # noqa: E402


def tab(cols, rows):
    return {'columns': cols, 'rows': rows}


def fn(fid, name, state, classes, cuts=2, stem=None, **kw):
    f = {'id': fid, 'name': name, 'state': state, 'set': 'target', 'classes': classes,
         'cuts': [{}] * cuts, 'stem': stem or name, 'entry': int(fid[2:], 16), 'hyps': [],
         'nonvacuity': 'nv', 'snapshot': 'snap', 'service': False, 'census': {'finished': True}}
    f.update(kw)
    return f


def item(i, kind, tier, ts, usd, outcome='closed', agent='A'):
    return {'id': i, 'kind': kind, 'tier': tier, 'ts': ts, 'outcome': outcome, 'agent': agent,
            'cost': {'usd': usd}}


def sample():
    m = {'functions': [
        fn('f_80000010', 'root.guestMain', 'assumed', ['size:<=150']),
        fn('f_80000020', 'svc', 'service', ['size:<=150', 'ecall'], service=True),
        fn('f_80000030', 'a', 'closed+sail', ['size:<=150', 'irreducible']),
        fn('f_80000040', 'big', 'in-proof', ['size:>3000'], cuts=400),
        fn('f_80000050', 'big2', 'ready', ['size:>3000'], cuts=10),
        fn('f_80000060', 'mem.rotate__anon_1', 'closed+sail', ['size:<=150'], stem='mem.rotate'),
        fn('f_80000070', 'mem.rotate__anon_2', 'closed+sail', ['size:<=150'], stem='mem.rotate'),
    ]}
    cls_cols = ['class', 'closed', 'closed-on-assumptions', 'conditional', 'open', 'total']
    met = {
        'generated': '2026-11-29T00:00:00Z',
        'coverage': {'cut_points_by_class': tab(cls_cols, [
            ['size:<=150', 10, 0, 0, 5, 15], ['size:>3000', 0, 0, 0, 410, 410],
            ['irreducible', 0, 0, 0, 2, 2]])},
        'effort': {'unattributed_share': 0.2, 'unattributed_usd': 20.0, 'session_usd': 100.0,
                   'by_agent': tab(['agent', 'session usd', 'in items usd', 'unattributed usd',
                                    'unattributed share', 'unknown-cost requests'],
                                   [['coordinator', 30, 10, 20, 0.67, 0]])},
        'census': {'cut_points': 100, 'cut_points_finished': 95, 'cut_share_finished': 0.95,
                   'functions_skipped': 0, 'not_finished': tab(['fn', 'name', 'cut points', 'phase',
                                                                'why'], []),
                   'by_class': tab(['class', 'finished functions'], [['size:<=150', 3]])},
        'replay': {'items': 10},
        'reuse': {'ratios': tab(['stem', 'first copy', 'copy', 'state', 'first usd', 'copy usd',
                                 'usd ratio', 'tokens ratio'],
                                [['mem.rotate', 'f_80000060', 'f_80000070', 'closed+sail', 10.0,
                                  1.0, 0.1, 0.2]])},
        'forecast': {'unit': 'leaf', 'open_leaves': 1000, 'open_cut_points': 400,
                     'totals_usd': {'p25': 100, 'p50': 150, 'p75': 250},
                     'totals_tokens': {'p25': 1e9, 'p50': 2e9, 'p75': 3e9},
                     'unsampled_share': 0.8, 'sample_functions': ['f_80000030'],
                     'by_band': tab(['size band', 'open leaves', 'sample functions', '$/leaf p50',
                                     'tokens/leaf p50', '$ p25', '$ p50', '$ p75', 'tokens p25',
                                     'tokens p50', 'tokens p75'],
                                    [['size:<=150', 200, 2, 0.5, 1e6, 80, 100, 120, 1, 2, 3],
                                     ['size:>3000', 800, 'pooled', 0.6, 2e6, 20, 50, 130, 1, 2, 3]]),
                     'by_class': tab(['class', 'sample functions', '$ p50', 'tokens p50'],
                                     [['size:<=150', 2, 100, 2e9]])},
    }
    since = '2026-11-28T21:00:00Z'
    items = [
        item(1, 'cut_lemma', 1, '2026-11-28T20:00:00Z', 9.0),          # before S26: not counted
        item(2, 'cut_lemma', 1, '2026-11-28T22:00:00Z', 0.02),
        item(3, 'cut_lemma', 1, '2026-11-28T22:01:00Z', 0.02, agent='Bad'),   # tier1_invalid
        item(4, 'cut_lemma', 2, '2026-11-28T22:02:00Z', 0.20),
        item(5, 'leaf', 2, '2026-11-28T22:03:00Z', 3.00),
        item(6, 'leaf', 1, '2026-11-28T22:04:00Z', 0.05),
        item(7, 'leaf', 2, '2026-11-28T22:05:00Z', 1.00, outcome='open'),
        item(8, 'replay', 1, '2026-11-28T22:06:00Z', 0.01),
        item(9, 'contract', 2, '2026-11-28T22:07:00Z', 5.00),
    ]
    ctx = {'check_fails': [], 'waivers': {}, 'routing_exists': True, 'items': items,
           'invalid': {('Bad', 3)}, 'since': since, 'since_commit': 'abcdef0123',
           'counts_now': Counter(leaf=30, cut_lemma=12), 'counts_base': Counter(leaf=10, cut_lemma=2),
           'replay_rows': [{'kind': 'cut_lemma', 'class': '@CutOK', 'hit': True, 'attempts': 1,
                            'usd': 0.01, 'tokens': 100, 'ledger_ids': [8]},
                           {'kind': 'cut_lemma', 'class': '@CutOK', 'hit': False, 'attempts': 5,
                            'usd': 0.02, 'tokens': 300, 'ledger_ids': [1]}],
           'commit': 'deadbee'}
    return met, m, ctx


class TestRouting(unittest.TestCase):
    def test_measures(self):
        met, m, ctx = sample()
        rm = report.routing_measures(ctx)
        # closed leaf/cut-lemma items after S26, invalid left out: 2 (t1), 4 (t2), 5 (t2), 6 (t1)
        self.assertEqual((rm['closed'], rm['tier1'], rm['invalid']), (4, 2, 1))
        self.assertAlmostEqual(rm['share'], 0.5)
        # dollars: every post-S26 item of the kind, any tier or outcome; replay not counted
        self.assertAlmostEqual(rm['leaf']['usd'], 4.05)
        self.assertEqual(rm['leaf']['new'], 20)
        self.assertAlmostEqual(rm['leaf']['per'], 4.05 / 20)
        self.assertAlmostEqual(rm['cut_lemma']['per'], 0.24 / 10)
        # replay rows of post-S26 ledger items only
        self.assertEqual(rm['replay'][('cut_lemma', '@CutOK')]['items'], 1)

    def test_gate_fails_on_leaf_cost_only(self):
        met, m, ctx = sample()
        meas, res, ch = report.gate_routing(met, m, ctx)
        self.assertEqual(res, 'FAIL')  # $/leaf 0.20 > 0.15; share 50% and $/cut lemma pass
        self.assertIn('2 of 4', meas)
        self.assertEqual(len(ch), 1)
        self.assertIn('leaves', ch[0])

    def test_no_boundary_is_not_measured(self):
        met, m, ctx = sample()
        ctx['since'] = None
        self.assertEqual(report.gate_routing(met, m, ctx)[1], 'not measured')


class TestGates(unittest.TestCase):
    def setUp(self):
        self.met, self.m, self.ctx = sample()

    def results(self):
        return {g: r for g, _, _, r, _ in report.gates(self.met, self.m, self.ctx)}

    def test_results(self):
        r = self.results()
        self.assertEqual(r['Tracking'], 'pass')
        self.assertEqual(r['No assumed callees'], 'pass')
        self.assertEqual(r['Census'], 'pass')
        self.assertEqual(r['Class coverage'], 'FAIL')
        self.assertEqual(r['Reuse'], 'not measured')  # two rows of REUSE_ROWS have no data
        self.assertEqual(r['Contracts'], 'pass')
        self.assertEqual(r['Forecast'], 'FAIL')     # unsampled 80%

    def test_tracking_waivers_and_unattributed(self):
        self.ctx['waivers'] = {'f_80000030': ['snapshot']}
        self.met['effort']['unattributed_share'] = 0.31
        meas, res, ch = report.gate_tracking(self.met, self.m, self.ctx)
        self.assertEqual(res, 'FAIL')
        self.assertIn('1 functions, 1 requirements', meas)
        self.assertEqual(len(ch), 2)
        self.assertIn('coordinator', ch[1])

    def test_assumed_and_hypotheses(self):
        f = self.m['functions'][2]
        f['hyps'] = [{'name': 'hS', 'type': 'svc spec', 'spec_entries': [0x80000020]},
                     {'name': 'hG', 'type': 'guestMain spec', 'spec_entries': [0x80000010]},
                     {'name': 'hX', 'type': 'other', 'spec_entries': []}]
        meas, res, ch = report.gate_assumed(self.met, self.m, self.ctx)
        self.assertEqual(res, 'FAIL')
        self.assertIn('`a`.`hX`', meas)
        self.assertNotIn('hS', meas)
        self.assertNotIn('hG', meas)
        self.m['functions'][4]['state'] = 'assumed'
        self.assertIn('prove `big2`', report.gate_assumed(self.met, self.m, self.ctx)[2][0])

    def test_class_coverage_candidate_prefers_in_proof(self):
        meas, res, ch = report.gate_classes(self.met, self.m, self.ctx)
        self.assertIn('`size:>3000`', meas)
        self.assertNotIn('`irreducible`,', meas)  # its census finished: covered
        self.assertIn('`big` (f_80000040, 400 cut points, in-proof)', ch[0])
        self.m['functions'][2]['census'] = {'finished': False}
        self.assertIn('`irreducible`', report.gate_classes(self.met, self.m, self.ctx)[0])

    def test_reuse(self):
        meas, res, ch = report.gate_reuse(self.met, self.m, self.ctx)
        self.assertIn('= 0.1', meas)
        self.assertIn('sort.block.block second copy: not measured (S28 step 4)', meas)
        self.met['reuse']['ratios']['rows'][0][6] = 0.5
        self.assertEqual(report.gate_reuse(self.met, self.m, self.ctx)[1], 'FAIL')

    def test_contracts(self):
        self.m['functions'][5]['snapshot'] = None
        meas, res, ch = report.gate_contracts(self.met, self.m, self.ctx)
        self.assertEqual(res, 'FAIL')
        self.assertIn('without a snapshot test: 1 (`mem.rotate__anon_1`)', meas)

    def test_forecast_change_names_unsampled_band(self):
        meas, res, ch = report.gate_forecast(self.met, self.m, self.ctx)
        self.assertIn('p75/p25 2.50', meas)
        self.assertIn('`size:>3000` (800 open leaves', ch[0])
        self.assertIn('`big`', ch[0])


class TestRender(unittest.TestCase):
    def test_build_and_splice(self):
        met, m, ctx = sample()
        gen = report.build(met, m, ctx)
        self.assertTrue(gen.startswith(report.BEGIN))
        self.assertTrue(gen.rstrip().endswith(report.END))
        self.assertIn('| Routing |', gen)
        self.assertIn('### Class table', gen)
        self.assertIn('$100', gen)       # forecast p25
        self.assertIn('1.0 G', gen)      # forecast tokens p25
        self.assertNotIn('go decision: go', gen.lower())
        hand = '## S28\n\nhand text\n'
        first = report.splice(hand, gen)
        self.assertTrue(first.startswith(report.BEGIN))
        self.assertTrue(first.endswith(hand))
        met['generated'] = '2026-11-30T00:00:00Z'
        second = report.splice(first, report.build(met, m, ctx))
        self.assertEqual(second.count(report.BEGIN), 1)
        self.assertIn('2026-11-30', second)
        self.assertNotIn('2026-11-29T00', second)
        self.assertTrue(second.endswith(hand))
        self.assertEqual(report.splice(second, report.build(met, m, ctx)), second)

    def test_formatting(self):
        self.assertEqual(report.usd(12345.6), '$12,346')
        self.assertEqual(report.usd(0.004), '$0.004')
        self.assertEqual(report.tok(42.8e9), '42.8 G')
        self.assertEqual(report.manual_counts({'functions': [{'cuts': [
            {'cut_lemma': 'manual', 'leaves': [{'state': 'manual'}, {'state': 'auto'}]},
            {'cut_lemma': 'auto', 'leaves': [{'state': 'manual'}]}]}]}),
            Counter(cut_lemma=1, leaf=2))


if __name__ == '__main__':
    unittest.main()
