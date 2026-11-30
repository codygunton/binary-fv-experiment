"""zmap upgrade classify (plan S32 step 4) on small synthetic images."""
import os
import sys
import unittest
from unittest import mock

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, TOOLS)

from zmap import elfread, upgrade  # noqa: E402


def fn(entry, name, body, blocks=None, edges=(), cuts=None, calls=(), state=None, set_='target'):
    """A function record and its instructions. `body` lines may name `{e}` (the entry) and
    `{c}` (the callee entry passed through `calls`)."""
    insns = {}
    for k, line in enumerate(body):
        pc = entry + 4 * k
        mn, _, ops = line.partition(' ')
        ins = elfread.parse_insn(f'{pc:x}: 00000000 \t{mn}\t{ops}')
        insns[pc] = ins
    end = entry + 4 * len(body)
    blocks = blocks or [(0, len(body))]
    rec = {
        'id': f'f_{entry:x}', 'name': name.split(' ')[0], 'aliases': [], 'entry': entry,
        'size': end - entry, 'n_instr': len(body), 'set': set_,
        'blocks': [{'start': entry + 4 * a, 'end': entry + 4 * b, 'kind': 'plain',
                    'succ': [entry + 4 * t for f, t, _ in edges if f == a]} for a, b in blocks],
        'edges': [{'from': entry + 4 * f, 'to': entry + 4 * t, 'kind': kd} for f, t, kd in edges],
        'loops': [], 'calls': [{'site': entry + 4 * s, 'kind': 'direct', 'targets': [t]}
                               for s, t in calls],
        'cuts': [{'pc': entry + 4 * k, 'why': why} for k, why in (cuts or [(0, 'entry')])],
    }
    if state:
        rec['state'] = state
    return rec, insns


def image(*fns, sha='x'):
    insns, symbols = {}, {}
    for rec, ins in fns:
        insns.update(ins)
        symbols[rec['entry']] = [(rec['size'], rec.pop('_key', None) or rec['name'])]
    return upgrade.Image({'elf_sha256': sha, 'functions': [r for r, _ in fns]}, symbols, insns)


CALLEE = ['addi a0, a0, 0x1', 'jalr zero, 0x0(ra)']


def caller(e, callee_entry, reg='a1', extra=()):
    hi = (callee_entry - (e + 4)) >> 12
    lo = (callee_entry - (e + 4)) - (hi << 12)
    return ['addi sp, sp, -0x10', f'auipc ra, {hi:#x}', f'jalr ra, {lo:#x}(ra)',
            f'addi {reg}, a0, 0x0', *extra, 'jalr zero, 0x0(ra)']


class Names(unittest.TestCase):
    def test_stem(self):
        self.assertEqual(upgrade.stem('sort.block.block__anon_9057'), 'sort.block.block__#')
        self.assertEqual(upgrade.stem('a.b__anon_5051__struct_5392.lessThan'), 'a.b__#__#.lessThan')
        self.assertEqual(upgrade.stem('logN.5'), 'logN')
        self.assertFalse(upgrade.has_ids('rlp.decodeItem'))

    def test_keys_are_whole_symbol_names(self):
        out = ('Symbol table:\n'
               '  14277: 00000000800dfe5c   792 FUNC    LOCAL  DEFAULT     1 '
               'hash_map.HashMapUnmanaged([20]u8,[]const u8,main.HashContext,80).grow\n'
               '  14278: 00000000800dfe5c   12 FUNC    LOCAL  DEFAULT     1 short\n'
               '  14279: 00000000800e0000   0 FUNC    LOCAL  DEFAULT     1 empty\n')
        with mock.patch.object(upgrade.elfread, 'tool', return_value=out):
            keys = upgrade.keys_of(upgrade.elf_symbols('elf'))
        self.assertEqual(keys, {0x800dfe5c: (
            'hash_map.HashMapUnmanaged([20]u8,[]const u8,main.HashContext,80).grow', ['short'])})


class Classes(unittest.TestCase):
    def classify(self, old, new):
        rep = upgrade.classify(image(*old), image(*new))
        return {r['key']: r for r in rep['functions']}, rep

    def test_moved_only(self):
        old = [fn(0x1000, 'f', caller(0x1000, 0x2000)), fn(0x2000, 'g', CALLEE)]
        new = [fn(0x1100, 'f', caller(0x1100, 0x5000)), fn(0x5000, 'g', CALLEE)]
        rows, rep = self.classify(old, new)
        self.assertEqual(rows['f']['class'], 'A')
        self.assertEqual(rows['g']['class'], 'A')
        self.assertEqual(rep['summary']['target']['A'], {'functions': 2, 'cuts': 2})

    def test_callee_change_is_not_moved_only(self):
        old = [fn(0x1000, 'f', caller(0x1000, 0x2000), calls=[(2, 'f_2000')]),
               fn(0x2000, 'g', CALLEE), fn(0x3000, 'h', CALLEE)]
        new = [fn(0x1000, 'f', caller(0x1000, 0x3000), calls=[(2, 'f_3000')]),
               fn(0x2000, 'g', CALLEE), fn(0x3000, 'h', CALLEE)]
        rows, _ = self.classify(old, new)
        self.assertEqual(rows['f']['class'], 'C')  # same mnemonics, call site target differs

    def test_same_shape(self):
        old = [fn(0x1000, 'f', caller(0x1000, 0x2000, 'a1')), fn(0x2000, 'g', CALLEE)]
        new = [fn(0x1000, 'f', caller(0x1000, 0x2000, 'a2')), fn(0x2000, 'g', CALLEE)]
        rows, rep = self.classify(old, new)
        self.assertEqual(rows['f']['class'], 'B')
        self.assertEqual(rep['summary']['target']['B']['cuts_same_role'], 1)

    def test_changed_and_cut_shares(self):
        body = ['addi a0, a0, 0x1', 'beq a0, zero, {t}', 'addi a1, a1, 0x1', 'jalr zero, 0x0(ra)']

        def make(e, extra):
            b = [*extra, *body]
            k = len(extra)
            lines = [x.format(t=hex(e + 4 * (k + 3))) for x in b]
            return fn(e, 'f', lines, blocks=[(0, k + 2), (k + 2, k + 3), (k + 3, k + 4)],
                      edges=[(0, k + 2, 'fall'), (0, k + 3, 'taken'), (k + 2, k + 3, 'fall')],
                      cuts=[(0, 'entry'), (k + 3, 'ret')])
        rows, rep = self.classify([make(0x1000, [])], [make(0x1000, ['addi a2, a2, 0x2'])])
        r = rows['f']
        self.assertEqual(r['class'], 'C')
        # the ret cut moves by one instruction: its role label survives, its offset does not
        self.assertEqual((r['cuts_aligned'], r['cuts_same_offset'], r['cuts_same_role']), (2, 1, 2))

    def test_gone_and_new(self):
        old = [fn(0x1000, 'f', CALLEE), fn(0x2000, 'g', CALLEE)]
        new = [fn(0x1000, 'f', CALLEE), fn(0x3000, 'k', CALLEE)]
        rows, rep = self.classify(old, new)
        self.assertEqual(rows['g']['class'], 'D')
        self.assertEqual([t['key'] for t in rep['new_targets']], ['k'])

    def test_proved_summary_uses_state(self):
        old = [fn(0x1000, 'f', CALLEE, state='closed+sail'), fn(0x2000, 'g', CALLEE, state='ready')]
        _, rep = self.classify(old, [fn(0x1000, 'f', CALLEE), fn(0x2000, 'g', CALLEE)])
        self.assertEqual(rep['summary']['proved']['A']['functions'], 1)
        self.assertEqual(rep['summary']['target']['A']['functions'], 2)


class Matching(unittest.TestCase):
    def test_anon_matches_closest_instance(self):
        a = ['addi a0, a0, 0x1', 'mul a0, a0, a1', 'mul a0, a0, a1', 'jalr zero, 0x0(ra)']
        b = ['lbu a0, 0x0(a0)', 'sb a0, 0x0(a1)', 'lbu a0, 0x1(a0)', 'jalr zero, 0x0(ra)']
        old = image(fn(0x1000, 'mem.swap__anon_1', a), fn(0x2000, 'mem.swap__anon_2', b))
        new = image(fn(0x1000, 'mem.swap__anon_7', b), fn(0x2000, 'mem.swap__anon_8', a))
        pairs = upgrade.match(old, new)
        self.assertEqual(pairs['f_1000'][0].key, 'mem.swap__anon_8')
        self.assertEqual(pairs['f_2000'][0].key, 'mem.swap__anon_7')

    def test_auipc_value_followed_across_a_join(self):
        # auipc before a branch; the store after the join still forms the same data address
        def make(e, data):
            hi = (data - e) >> 12
            lo = (data - e) - (hi << 12)
            lines = [f'auipc a3, {hi:#x}', f'ld a0, {lo:#x}(a3)', 'beq a0, zero, {t}',
                     'addi a0, a0, 0x1', f'sd a0, {lo:#x}(a3)', 'jalr zero, 0x0(ra)']
            lines = [x.format(t=hex(e + 16)) for x in lines]
            return fn(e, 'f', lines, blocks=[(0, 3), (3, 4), (4, 6)],
                      edges=[(0, 3, 'fall'), (0, 4, 'taken'), (3, 4, 'fall')])
        old, new = image(make(0x1000, 0x20001100)), image(make(0x1000, 0x20001ff8))
        self.assertEqual(old.fns[0].tokens, new.fns[0].tokens)
        self.assertIn('sd a0,ADDR(a3)', old.fns[0].tokens)


if __name__ == '__main__':
    unittest.main()
