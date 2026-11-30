"""Forecast corrections of plan S34 step 5: duplicate-key `sort.block.block` copies, family
first-copy rates with the reuse exception, and the sampled-class rule."""
import os
import sys
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, TOOLS)

from zmap import metrics  # noqa: E402


def fn(fid, state='ready', stem=None, cls=('size:<=150', 'loops:0'), cuts=10, closed=0):
    return {'id': fid, 'name': fid, 'set': 'target', 'state': state, 'service': False,
            'stem': stem or fid, 'classes': list(cls) + (['generic-copy'] if stem else []),
            'cuts': list(range(cuts)), 'vc_cuts': False, 'open_cuts': cuts,
            'cut_points': [{'pc': k, 'closed': k < closed} for k in range(cuts)]}


def item(fid, usd, tokens, ts, kind='leaf'):
    return {'fn': fid, 'item': f'{fid}-{kind}', 'kind': kind, 'ts': ts,
            'cost': {'usd': usd, 'totalTokens': tokens}}


def proved(fid, usd, tokens, ts):
    """A fully ledgered function's items: a contract item and one costed leaf."""
    return [item(fid, 0.0, 0, ts, kind='contract'), item(fid, usd, tokens, ts)]


def run(fs, items, distinct=None):
    m = {'functions': fs}
    fc = metrics.forecast(m, fs, items, distinct_keys=distinct)
    return fc, {f['id']: f['forecast'] for f in fs}, {r[0]: r for r in fc['by_copy']['rows']}


class DuplicateKeys(unittest.TestCase):
    def test_duplicate_copy_uses_ref_cost_over_377(self):
        ref = metrics.DUP_KEYS_REF
        fs = [fn(ref, 'closed+sail', 'sort.block.block', cuts=465),
              fn('f_dup', stem='sort.block.block', cuts=100),
              fn('f_dis', stem='sort.block.block', cuts=100)]
        items = proved(ref, 377.0, 3770, '2026-01-01T00:00:00Z')
        distinct = {'f_dup': {'distinct': False}, 'f_dis': {'distinct': True}}
        fc, per, rows = run(fs, items, distinct)
        self.assertEqual(rows['f_dup'][2:5], ['duplicate keys', 'cut', 100])
        self.assertEqual(per['f_dup']['p50'], 100.0)            # $377 / 377 cut points x 100
        self.assertEqual(per['f_dup']['p25'], per['f_dup']['p75'])
        self.assertEqual(per['f_dup']['tokens_p50'], 1000)
        # distinct keys: the family's first-copy rate, $377 over its 465 cut points
        self.assertEqual(rows['f_dis'][2], 'first copy')
        self.assertEqual(per['f_dis']['p50'], round(100 * 377 / 465, 2))
        self.assertEqual(fc['totals_usd']['p50'], round(100 + 100 * 377 / 465))

    def test_flag_comes_from_the_record(self):
        ref = metrics.DUP_KEYS_REF
        fs = [fn(ref, 'closed+sail', 'sort.block.block', cuts=465),
              fn('f_dup', stem='sort.block.block', cuts=100)]
        items = proved(ref, 377.0, 3770, '2026-01-01T00:00:00Z')
        _, _, rows = run(fs, items)                              # no record: first-copy rule
        self.assertEqual(rows['f_dup'][2], 'first copy')


class FamilyRates(unittest.TestCase):
    def setUp(self):
        self.fs = [fn('f_r0', 'closed+sail', 'mem.rotate'), fn('f_r1', 'closed+sail', 'mem.rotate'),
                   fn('f_r2', stem='mem.rotate'),
                   fn('f_m0', 'closed+sail', 'merge'), fn('f_m1', 'closed+sail', 'merge'),
                   fn('f_m2', stem='merge'),
                   fn('f_s0', 'closed+sail', 'swap'), fn('f_s1', 'in-proof', 'swap'),
                   fn('f_s2', stem='swap'),
                   fn('f_x', cls=('size:<=150', 'loops:0'))]
        t0, t1 = '2026-01-01T00:00:00Z', '2026-01-02T00:00:00Z'
        # f_r1: proved from the family contract, no contract item of its own (as the real copies)
        self.items = (proved('f_r0', 20.0, 200, t0) + [item('f_r1', 2.0, 40, t1)]
                      + proved('f_m0', 10.0, 100, t0) + proved('f_m1', 15.0, 150, t1)
                      + proved('f_s0', 10.0, 100, t0) + [item('f_s1', 1.0, 10, t1)])
        self.fc, self.per, self.rows = run(self.fs, self.items)

    def test_ratio_under_04_keeps_reuse_discount(self):
        # first copy $2/cut, measured later-copy ratio 0.1 ($), 0.2 (tokens)
        self.assertEqual(self.rows['f_r2'][2], 'reuse discount')
        self.assertEqual(self.per['f_r2']['p50'], 2.0)
        self.assertEqual(self.per['f_r2']['tokens_p50'], 40)

    def test_ratio_from_04_costs_first_copy_rate(self):
        self.assertEqual(self.rows['f_m2'][2], 'first copy')
        self.assertEqual(self.per['f_m2']['p50'], 10.0)

    def test_unfinished_later_copy_is_not_a_measured_ratio(self):
        # f_s1 is in proof at 0.1 of the first copy: not measured, so first-copy rate
        self.assertEqual(self.rows['f_s1'][2], 'first copy')
        self.assertEqual(self.per['f_s2']['p50'], 10.0)

    def test_copies_leave_their_band(self):
        band = next(r for r in self.fc['by_band']['rows'] if r[0] == 'size:<=150')
        self.assertEqual(band[1], 10)                             # only f_x
        copies = sum(r[7] for r in self.fc['by_copy']['rows'])
        self.assertEqual(self.fc['totals_usd']['p50'], round(10 * band[3] + copies))


class SampledClasses(unittest.TestCase):
    def test_closed_or_30_closed_cuts_with_cost(self):
        fs = [fn('f_c', 'closed+sail', cls=('size:<=150', 'loops:0', 'irreducible')),
              fn('f_p', 'in-proof', cls=('size:151-600', 'loops:1-3', 'jump-table'),
                 cuts=40, closed=30),
              fn('f_q', 'in-proof', cls=('size:601-3000', 'loops:>3', 'ecall'), cuts=40, closed=29),
              fn('f_z', 'in-proof', cls=('size:>3000', 'loops:>3', 'recursive'), cuts=40, closed=30)]
        items = [item('f_p', 5.0, 50, 't'), item('f_q', 5.0, 50, 't')]
        led = metrics.ledger_by_fn({'functions': fs}, items)
        s = metrics.sampled_classes({'functions': fs}, led)
        self.assertIn('irreducible', s)                          # closed, no ledger needed
        self.assertIn('jump-table', s)                           # 30 closed cut points, costed
        self.assertNotIn('ecall', s)                             # 29 closed cut points
        self.assertNotIn('recursive', s)                         # 30 closed, no ledgered cost
        fc, _, _ = run(fs, items)
        # open cut points: f_p 40 (sampled), f_q 40 and f_z 40 (unsampled)
        self.assertEqual(fc['unsampled_share'], round(80 / 120, 4))


if __name__ == '__main__':
    unittest.main()
