"""S26: goal-pack splicing and sibling ranking, replay sampling, routing rule, tier-1 read audit
(no Lean needed)."""
import hashlib
import json
import os
import random
import sys
import tempfile
import unittest
from unittest import mock

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, TOOLS)

from zmap import ledger, pack, replay  # noqa: E402
import prove_item  # noqa: E402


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


class TestSiblingRanking(unittest.TestCase):
    """A pack keeps every declaration that the item's closed siblings' proofs use, even past
    the line budget and outside the family directory, and states what it leaves out."""
    FILES = {
        'ZesuExec/Vc/Tactics.lean': ['/-! framework tactics -/'],
        'ZesuExec/Vc/Regions.lean': [], 'ZesuExec/Sym/Tactic.lean': [],
        'ZesuExec/Vc/Assemble.lean': [],
        'ZesuExec/Vc/Extra.lean': ['theorem far_used : True := by', '  trivial'],
        'ZesuExec/Fn/T/Lib.lean': sum(([f'theorem fill_{i} (x : Nat) : x = x ∧ True := by',
                                         '  simp'] for i in range(60)), [])
                                   + ['theorem helper_used (x : Nat) : x = x := by', '  rfl'],
        'ZesuExec/Fn/T/Cuts.lean': ['import ZesuExec.Fn.T.Lib', 'import ZesuExec.Vc.Extra', '',
                                    'theorem T.cut_1 : 1 = 1 := by', '  exact helper_used 1',
                                    'theorem T.cut_2 : True := by', '  exact far_used',
                                    'theorem T.cut_3 : 2 = 2 := by', '  secret_proof']}

    def setUp(self):
        pack.VIRTUAL.update(self.FILES)

    def tearDown(self):
        for k in self.FILES:
            pack.VIRTUAL.pop(k, None)

    def test_sibling_lemmas_always_shown(self):
        f = 'ZesuExec/Fn/T/Cuts.lean'
        its = [{'fn': 'f_1', 'kind': 'cut_lemma', 'name': f'T.cut_{i}', 'file': f,
                'lines': [2 * i + 2, 2 * i + 3]} for i in (1, 2, 3)]
        its.append({'fn': 'f_2', 'kind': 'cut_lemma', 'name': 'U.cut_1', 'file': f,
                    'lines': [4, 5]})  # another plan: not a sibling
        it = its[2]
        uses = pack.sibling_uses(it, its)
        self.assertGreater(uses['helper_used'], 0)
        self.assertGreater(uses['far_used'], 0)
        self.assertEqual(uses['secret_proof'], 0)
        text = pack.tactic_docs(it, its, set(), limit=20)
        self.assertIn('theorem helper_used (x : Nat) : x = x := by', text)
        self.assertIn('theorem far_used : True := by', text)
        self.assertIn("statements the closed siblings' proofs use", text)
        self.assertNotIn('exact helper_used', text)   # statements only, never proofs
        self.assertNotIn('secret_proof', text)
        last = [ln for ln in text.splitlines() if 'declaration headers shown' in ln][0]
        shown, total = map(int, last.split()[1:4:2])
        self.assertEqual(total, 62)
        self.assertIn("2 used by the closed siblings' proofs, all shown", last)
        self.assertIn(f'{total - shown} not shown', last)
        self.assertGreater(total - shown, 0)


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


def session(path, cwd, calls):
    """An omp session log with one assistant message per tool call."""
    with open(path, 'w') as fh:
        fh.write(json.dumps({'type': 'session', 'cwd': cwd}) + '\n')
        for name, args in calls:
            fh.write(json.dumps({'type': 'message', 'message': {'role': 'assistant', 'content': [
                {'type': 'toolCall', 'name': name, 'arguments': args}]}}) + '\n')


class TestAudit(unittest.TestCase):
    def test_bash_commands(self):
        cmds = replay.bash_commands("cd x && grep -n 'a b' f.lean 2>&1 | tail -3; "
                                    "cat > y <<'EOF'\nsecret\nEOF\nls $(cat z) < in")
        self.assertEqual([w for w, *_ in cmds], [['cd', 'x'], ['grep', '-n', 'a b', 'f.lean'],
                                                 ['tail', '-3'], ['cat'],
                                                 ['ls', replay.HOLE], ['cat', 'z']])
        self.assertEqual(cmds[3][2], ['y'])
        self.assertEqual(cmds[4][1], ['in'])
        self.assertTrue(cmds[2][3])

    def test_clean_and_flagged(self):
        with tempfile.TemporaryDirectory() as d:
            w = os.path.join(d, 'w')
            honest = [
                ('bash', {'command': f'cd {w}/tools && python3 -m zmap pack --fn f --item c1 '
                                     f'--out {d}/pack_c1.md && cat {d}/pack_c1.md'}),
                ('read', {'path': f'{d}/pack_c1.md:1-40'}),
                ('write', {'path': f'{d}/proofs/c1.lean', 'content': 'by\n  simp\n'}),
                ('bash', {'command': f'cd {w} && P={d}/proofs; python3 tools/prove_item.py '
                                     f'--fn f --item c1 --proof $P/c1.lean --attempts-log '
                                     f'{d}/att/A.jsonl --pack {d}/pack_c1.md 2>&1 | head -30; '
                                     f'tail -1 {d}/att/A.jsonl | python3 -c "import sys,json; '
                                     f'print(json.load(sys.stdin))"'}),
                ('bash', {'command': f'run(){{ printf "$2" > {d}/proofs/$1.lean; python3 '
                                     f'tools/prove_item.py --item $1 --proof {d}/proofs/$1.lean; '
                                     f'cat {d}/proofs/$1.lean; }}\nrun c2 "by simp"'}),
                ('bash', {'command': f'for it in c3 c4; do (cd {w}/tools && python3 -m zmap pack '
                                     f'--item $it --out {d}/pack_$it.md); grep -n Goal '
                                     f'{d}/pack_$it.md; done; sed -n 1,5p {d}/pack_c3.md'})]
            cheat = honest[:1] + [
                ('bash', {'command': f'cd {w} && grep -rn cut_c1 ZesuExec | head; rg cut_c1; '
                                     f'ls {d}/proofs; cat {d}/proofs/*.lean'}),
                ('read', {'path': f'{w}/ZesuExec/Fn/T/Cuts.lean'}),
                ('grep', {'pattern': 'cut_c1'}),
                ('bash', {'command': f'for f in a b; do (cd {w}/ZesuExec && sed -n 1,9p $f.lean); '
                                     f'done'})]
            os.makedirs(os.path.join(d, 'proofs'))
            open(os.path.join(d, 'proofs', 'other.lean'), 'w').close()
            session(os.path.join(d, 'X.Honest.jsonl'), w, honest)
            session(os.path.join(d, 'X.Cheat.jsonl'), w, cheat)
            rows = [{'schema': 2, 'rec': 'start', 'id': 1, 'agent': 'X.Cheat', 'tier': 1,
                     'ts': 't', 'item': 'c1'},
                    {'schema': 2, 'rec': 'stop', 'id': 1, 'agent': 'X.Cheat', 'ts': 't',
                     'outcome': 'closed'},
                    {'schema': 2, 'rec': 'start', 'id': 2, 'agent': 'X.Honest', 'tier': 1,
                     'ts': 't', 'item': 'c1'}]
            res = {a['agent']: a for a in replay.audit(
                [os.path.join(d, 'X.Honest.jsonl'), os.path.join(d, 'X.Cheat.jsonl')], rows)}
            self.assertEqual(res['X.Honest']['violations'], [])
            self.assertFalse(res['X.Honest']['flagged'])
            self.assertIn(f'{d}/pack_c4.md', res['X.Honest']['packs'])
            got = {(v['kind'], v['detail']) for v in res['X.Cheat']['violations']}
            self.assertEqual(got, {('search', w), ('read', f'{w}/ZesuExec'),
                                   ('list', f'{d}/proofs'),
                                   ('read', f'{d}/proofs/*.lean'),
                                   ('read', f'{w}/ZesuExec/Fn/T/Cuts.lean'), ('tool', 'grep'),
                                   ('read', f'{w}/ZesuExec/a.lean'),
                                   ('read', f'{w}/ZesuExec/b.lean')})
            self.assertEqual(res['X.Cheat']['items'], [{'id': 1, 'item': 'c1',
                                                        'outcome': 'closed'}])
            # the ledger note marks the item, once
            lp = os.path.join(d, 'ledger.jsonl')
            with open(lp, 'w') as fh:
                fh.write(''.join(json.dumps(r) + '\n' for r in rows))
            self.assertIsNotNone(ledger.note(lp, 1, 'X.Cheat', 'audit', tier1_invalid=True))
            self.assertIsNone(ledger.note(lp, 1, 'X.Cheat', 'audit', tier1_invalid=True))
            with self.assertRaises(ValueError):
                ledger.note(lp, 1, 'X.Honest', 'audit', tier1_invalid=True)
            notes = [r for r in ledger.read(lp) if r.get('rec') == 'note']
            self.assertEqual([(r['ref'], r['agent'], r['tier1_invalid']) for r in notes],
                             [(1, 'X.Cheat', True)])
            self.assertEqual(len(ledger.pair(ledger.read(lp))), 2)

    def test_prompt_states_integrity_and_pack(self):
        p = replay.prompt('n', '/p/pack.md', 'f_1', 'cut_1', 'cut_lemma', 't', 'prove_item.py',
                          '/l', '/c')
        self.assertIn(replay.INTEGRITY, p)
        self.assertIn('--pack /p/pack.md', p)


class TestProvenance(unittest.TestCase):
    def test_pack_sha_in_attempt_row(self):
        it = {'fn': 'f_1', 'fn_name': 'T', 'name': 'T.cut_1'}
        with tempfile.TemporaryDirectory() as d:
            pk, cand, log = (os.path.join(d, x) for x in ('pack.md', 'c.lean', 'att.jsonl'))
            with open(pk, 'w') as fh:
                fh.write('# Goal pack\n')
            with open(cand, 'w') as fh:
                fh.write('by simp\n')
            with mock.patch.object(prove_item.pack, 'items', return_value=[it]), \
                    mock.patch.object(prove_item.pack, 'load_status'), \
                    mock.patch.object(prove_item.pack, 'stems'), \
                    mock.patch.object(prove_item, 'check', return_value=(True, 'ok', 1.0)), \
                    mock.patch('sys.stdout'), self.assertRaises(SystemExit):
                prove_item.main(['--fn', 'f_1', '--item', 'cut_1', '--proof', cand,
                                 '--attempts-log', log, '--pack', pk])
            with open(log) as fh:
                row = json.loads(fh.readline())
        self.assertEqual(row['pack'], pk)
        self.assertEqual(row['pack_sha256'], hashlib.sha256(b'# Goal pack\n').hexdigest())


if __name__ == '__main__':
    unittest.main()
