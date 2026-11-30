"""merge, queue and card on the committed static map with the legacy status fixture (plan S3)."""
import copy
import json
import os
import sys
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PACKAGE = os.path.dirname(TOOLS)
sys.path.insert(0, TOOLS)

from zmap import merge, pack, workqueue  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
STATIC = None


def setUpModule():
    global STATIC, STATUS, REVIEWS
    with open(os.path.join(PACKAGE, 'map', 'static.json')) as f:
        STATIC = json.load(f)
    with open(os.path.join(HERE, 'fixtures', 'status_legacy.json')) as f:
        STATUS = json.load(f)
    with open(os.path.join(PACKAGE, 'map', 'reviews.json')) as f:
        REVIEWS = json.load(f)


def run(status, ledger=()):
    return merge.merge(copy.deepcopy(STATIC), status, REVIEWS, list(ledger))


class Legacy(unittest.TestCase):
    def test_states(self):
        m = run(STATUS)
        by = {f['id']: f for f in m['functions']}
        self.assertEqual(sum(m['state_counts'].values()), 524)
        for fid in ('f_8004218c', 'f_800cb40c', 'f_800d677c', 'f_800d6554'):
            self.assertEqual(by[fid]['state'], 'closed+sail')
        for fid in ('f_800d6960', 'f_800d6274', 'f_800d5cb8'):
            self.assertEqual(by[fid]['state'], 'closed+compliance')
        # S13: the allocator has a draft contract (the legacy fixture holds no status for it)
        for fid in ('f_80042494', 'f_80041f38'):
            self.assertEqual(by[fid]['state'], 'contract-draft')
        self.assertEqual(by['f_800e06c0']['state'], 'service')  # memcpy
        self.assertEqual(by['f_800cb40c']['status_id'], 'F1')
        # S19: root.guestMain is the one assumed function (rule-11 exception)
        self.assertEqual(by['f_8003c8d8']['state'], 'assumed')
        kinds = {t['kind'] for t in m['trust']}
        self.assertEqual(kinds, {'service', 'contract-unreviewed', 'assumed', 'obligation'})
        # S28: computeHash owes sort.block.block__anon_10553's distinct keys, executeBlockStateless
        # (buildAccessedEntries inlined) __anon_9057's; S34: detectAndRecord's caller f_8001e8fc
        # owes its hash-map contracts' preconditions; open while unproved
        ob = [t for t in m['trust'] if t['kind'] == 'obligation']
        self.assertEqual([(t['fn'], t['from'], t['open']) for t in ob],
                         [('f_80012b64', 'f_80076ed0', True), ('f_8001e8fc', 'f_800cbb74', True),
                          ('f_800308b0', 'f_8006b858', True)])

    def test_card(self):
        m = run(STATUS)
        text = workqueue.card(m, workqueue.find(m, 'f_800cb40c'))
        self.assertIn('ensureTotalCapacity', text)
        self.assertIn('state: closed+sail', text)
        self.assertIs(workqueue.find(m, 'F1'), workqueue.find(m, 'f_800cb40c'))


class Conditional(unittest.TestCase):
    """A registered, assembled plan with one open leaf is `conditional` and heads the queue."""

    def test_open_leaf_first(self):
        status = copy.deepcopy(STATUS)
        status['functions'].append({
            'id': 'f_80000000', 'fn': 'TX', 'entry': 0x80000000, 'legacy': False,
            'assembled': True, 'open': ['leaf_800000c4_1'],
            'theorems': {'reach': False, 'spec': False, 'sail': False, 'compliance': False},
            'cuts': [{'pc': 0x800000c4, 'cut_lemma': 'manual', 'leaves': [
                {'i': 0, 'exit': 'at', 'target': 0x8000018c, 'state': 'auto', 'residual': None},
                {'i': 1, 'exit': 'call', 'target': 0x800d6960, 'state': 'open',
                 'residual': 'omega'}]}]})
        ledger = [{'fn': 'TX', 'kind': 'leaf', 'minutes': 3, 'outcome': 'closed',
                   'cost': {'usd': 0.5, 'requests': 2}}]
        m = run(status, ledger)
        tx = next(f for f in m['functions'] if f['id'] == 'f_80000000')
        self.assertEqual(tx['state'], 'conditional')
        self.assertEqual(tx['leaves'], {'auto': 1, 'manual': 0, 'open': 1})
        self.assertEqual(tx['cost']['all']['minutes'], 3)
        self.assertEqual(tx['cost']['all']['usd'], 0.5)
        leaf = tx['vc_cuts'][0]['leaves']
        self.assertEqual(leaf[0]['cfg']['target_kind'], 'cut')
        self.assertEqual(leaf[1]['cfg']['target_kind'], 'callee')
        q = workqueue.build_queue(m)
        self.assertEqual((q[0]['type'], q[0]['fn'], q[0]['i']), ('leaf', 'f_80000000', 1))
        self.assertEqual([it['rank'] for it in q], list(range(1, len(q) + 1)))


class AltCuts(unittest.TestCase):
    """Alt cuts (S28-engine-2): two plan cuts at one pc are one map cut point, closed only when
    every alt at the pc is closed."""

    @staticmethod
    def status(alt_leaf_state):
        status = copy.deepcopy(STATUS)
        leaf = {'i': 0, 'exit': 'ret', 'target': None, 'state': 'auto', 'residual': None}
        status['functions'].append({
            'id': 'f_80000000', 'fn': 'TX', 'entry': 0x80000000, 'legacy': False,
            'assembled': True, 'open': [],
            'theorems': {'reach': False, 'spec': False, 'sail': False, 'compliance': False},
            'cuts': [{'pc': 0x80000000, 'cut_lemma': 'manual', 'leaves': [dict(leaf)]},
                     {'pc': 0x800000c4, 'cut_lemma': 'manual', 'leaves': [dict(leaf)]},
                     {'pc': 0x800000c4, 'alt': 1, 'cut_lemma': 'auto',
                      'leaves': [dict(leaf, state=alt_leaf_state)]}]})
        return status

    def test_open_alt_keeps_cut_point_open(self):
        m = run(self.status('open'))
        tx = next(f for f in m['functions'] if f['id'] == 'f_80000000')
        self.assertEqual(tx['cut_points'], [
            {'pc': 0x80000000, 'alts': [0], 'closed': True},
            {'pc': 0x800000c4, 'alts': [0, 1], 'closed': False}])
        self.assertEqual(tx['open_cuts'], 1)
        self.assertEqual(tx['state'], 'conditional')
        self.assertEqual(tx['cut_lemmas'], {'auto': 1, 'manual': 2, 'open': 0})
        q = [it for it in workqueue.build_queue(m) if it.get('fn') == 'f_80000000']
        self.assertEqual([(it['type'], it['cut'], it.get('alt'), it['i']) for it in q],
                         [('leaf', 0x800000c4, 1, 0)])
        self.assertIn('leaf TX.leaf_c4_a1_0 at 0x800000c4 (TX+0xc4)', workqueue.describe(q[0]))

    def test_all_alts_closed(self):
        m = run(self.status('manual'))
        tx = next(f for f in m['functions'] if f['id'] == 'f_80000000')
        self.assertTrue(all(p['closed'] for p in tx['cut_points']))
        self.assertEqual(tx['open_cuts'], 0)
        self.assertEqual(tx['open_items'], 0)

    def test_pack_open_alt_statement(self):
        st = self.status('open')
        st['functions'][-1]['fn'] = 'ZesuExec.Fn.T.T'
        its = [it for it in pack.items({'functions': st['functions'][-1:]}, with_open=True)
               if it.get('open')]
        self.assertEqual([it['name'] for it in its], ['ZesuExec.Fn.T.T.leaf_c4_a1_0'])
        self.assertEqual(pack.open_statement(its[0]),
                         'theorem T.leaf_c4_a1_0 : LeafGoal T.plan T.plan.cuts[2]! '
                         '(T.plan.leavesAlt (addr% T + 0xc4) 1)[0]! := by')


if __name__ == '__main__':
    unittest.main()
