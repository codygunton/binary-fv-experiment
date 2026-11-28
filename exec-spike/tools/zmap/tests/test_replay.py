"""S26: goal-pack splicing, replay sampling, routing rule (no Lean needed)."""
import random
import unittest

from zmap import pack, replay


class TestSplice(unittest.TestCase):
    def test_split_at_body_skips_brackets_and_comments(self):
        lines = ['theorem t (h : a := b) : -- x := y',
                 '    P ⟨x, y⟩ /- := -/ := by',
                 '  simp']
        head, body = pack.split_at_body(lines, 1, 3)
        self.assertTrue(head.endswith('⟨x, y⟩ /- := -/ :='))
        self.assertEqual(body.strip(), 'by\n  simp')

    def test_banned_words(self):
        for bad in ('by sorry', 'by native_decide', 'axiom x : False', 'set_option maxHeartbeats 800000 in'):
            self.assertIsNotNone(pack.BANNED.search(bad), bad)
        for good in ('by simp', 'set_option maxHeartbeats 400000 in', 'by decide'):
            self.assertIsNone(pack.BANNED.search(good), good)

    def test_doc_headers_hide_proofs_and_items(self):
        lines = ['/-! module doc -/', '/-- doc -/', 'theorem a : True := by', '  trivial',
                 'theorem b : False := by', '  secret', 'macro "tac" : tactic => `(tactic| rfl)']
        blocks = pack.doc_headers(lines, skip=[(5, 6)])
        text = '\n'.join(x for _, ls in blocks for x in ls)
        self.assertIn('theorem a : True := by', text)
        self.assertNotIn('trivial', text)
        self.assertNotIn('theorem b', text)
        self.assertIn('macro "tac" : tactic', text)


class TestSample(unittest.TestCase):
    def items(self):
        out = []
        for fn, cls, n in (('A', 'cut', 50), ('A', 'post', 3), ('B', 'cut', 20), ('C', 'oblig', 1)):
            out += [{'fn': fn, 'fn_name': fn, 'cls': cls, 'name': f'{fn}.{cls}.{i}'} for i in range(n)]
        return out

    def test_every_stratum_and_size(self):
        s = replay.stratified(self.items(), 10, lambda x: (x['fn_name'], x['cls']), random.Random(1))
        self.assertEqual(len(s), 10)
        self.assertEqual({(x['fn_name'], x['cls']) for x in s},
                         {('A', 'cut'), ('A', 'post'), ('B', 'cut'), ('C', 'oblig')})
        self.assertEqual(len({x['name'] for x in s}), 10)

    def test_reproducible(self):
        k = lambda x: (x['fn_name'], x['cls'])  # noqa: E731
        a = replay.stratified(self.items(), 10, k, random.Random(26))
        b = replay.stratified(self.items(), 10, k, random.Random(26))
        self.assertEqual([x['name'] for x in a], [x['name'] for x in b])


class TestRouting(unittest.TestCase):
    def rows(self, kind, cls, hits, n, usd):
        return [{'kind': kind, 'class': cls, 'hit': i < hits, 'attempts': 1, 'usd': usd}
                for i in range(n)]

    def test_rule(self):
        rows = self.rows('leaf', 'post', 1, 10, 0.05) + self.rows('leaf', 'cut', 1, 10, 0.2) \
            + self.rows('leaf', 'tail', 0, 3, 0.01)
        t2c = {('leaf', 'post'): (5, 1.0), ('leaf', 'cut'): (5, 1.0)}
        t2k = {'leaf': (10, 1.0), 'proof': (20, 1.0)}
        tab = {(k, c): tier for k, c, *_, tier in replay.table(rows, t2c, t2k)}
        self.assertEqual(tab[('leaf', 'post')], 1)   # 0.05 < 0.1 x 1.0
        self.assertEqual(tab[('leaf', 'cut')], 2)    # 0.2 >= 0.1 x 1.0
        self.assertEqual(tab[('leaf', 'tail')], 2)   # no hit
        r = replay.routing(replay.table(rows, t2c, t2k), rows)
        self.assertEqual(replay.route(r, 'leaf', 'post'), (1, replay.TIER1_ATTEMPTS))
        self.assertEqual(replay.route(r, 'leaf', 'cut'), (2, 0))
        self.assertEqual(replay.route(r, 'contract', 'x'), (2, 0))
        self.assertEqual(replay.route({}, 'leaf', 'post'), (2, 0))


if __name__ == '__main__':
    unittest.main()
