#!/usr/bin/env python3
"""The network loop of `sort.block.block__anon_9057` (`0x8006b858`): every cut's form.

    SORTNET=/tmp/s28c2 python3 tools/sortnet/ana9057.py      (from exec-spike/)

Reads `$SORTNET/d9057.txt` (`llvm-objdump -d --no-show-raw-insn` of the function) and writes
`$SORTNET/forms9057.pkl`: for each cut of the loop (head, jump-table load, the five network
entries, the networks' comparator and `mem.swap` returns, their joins and the shared tail) its
range length `n` (0: any), phase, live registers and frame slots as loop values (`NT` of
`C9057/NetForms.lean`).

The pass is the one of `ana.py` (10553) adapted: a path-sensitive run of each network from the
loop head with the order bytes as concrete values, forking at each comparator call on its answer;
a `mem.swap` call (`a0`, `a1` = the pair's elements) exchanges the pair (no byte loop). Phases
(`Ph` of `C9057/NetForms.lean`): `inv`, `net j`, `ret1 j`, `ret2 j`, and at a non-return cut the
phase the path's next call decides: `pre2 j` (the second comparison follows), `presw j` (the
swap follows), else `net (j+1)` (pair `j` not exchanged). Cuts the five networks share (the
last pair's second comparison and swap, the range's end) get `n = 0` and a phase of the last pair
(`J.last`). Liveness is over the whole function (`ld`/`sd` of frame slots included).
"""
import collections
import os
import pickle
import re
import sys

W = os.environ.get('SORTNET', '/tmp/s28c2')
LO, HI = 0x8006b858, 0x80074838
LT, SWAP = 0x80074980, 0x80074838
HEAD, TBL, END, EXIT = 0x8006baa4, 0x8006bae8, 0x8006ba64, 0x8006d164
ARMS = {4: 0x8006bb0c, 5: 0x8006bc00, 6: 0x8006bb88, 7: 0x8006bbc4, 8: 0x8006bb44}
FS = 0x3330
NET = {4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)],
       5: [(0, 1), (3, 4), (2, 4), (2, 3), (1, 4), (0, 3), (0, 2), (1, 3), (1, 2)],
       6: [(1, 2), (4, 5), (0, 2), (3, 5), (0, 1), (3, 4), (2, 5), (0, 3), (1, 4), (2, 4), (1, 3), (2, 3)],
       7: [(1, 2), (3, 4), (5, 6), (0, 2), (3, 5), (4, 6), (0, 1), (4, 5), (2, 6), (0, 4), (1, 5), (0, 3),
           (2, 5), (1, 3), (2, 4), (2, 3)],
       8: [(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 3), (4, 6), (5, 7), (1, 2), (5, 6), (0, 4), (3, 7),
           (1, 5), (2, 6), (1, 4), (3, 6), (2, 4), (3, 5), (3, 4)]}
RN = {'zero': 0, 'ra': 1, 'sp': 2, 'gp': 3, 'tp': 4, 't0': 5, 't1': 6, 't2': 7, 's0': 8, 's1': 9,
      'a0': 10, 'a1': 11, 'a2': 12, 'a3': 13, 'a4': 14, 'a5': 15, 'a6': 16, 'a7': 17, 's2': 18,
      's3': 19, 's4': 20, 's5': 21, 's6': 22, 's7': 23, 's8': 24, 's9': 25, 's10': 26, 's11': 27,
      't3': 28, 't4': 29, 't5': 30, 't6': 31}
CALLER = [1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]
SAVEDR = [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

L = {}
order = []
for line in open(os.path.join(W, 'd9057.txt')):
    m = re.match(r'\s*([0-9a-f]{8}):\s+(\S+)\s*(.*)', line)
    if m:
        a = int(m.group(1), 16)
        if LO <= a < HI:
            L[a] = (m.group(2), m.group(3).split('<')[0].strip())
            order.append(a)
src = open('ZesuExec/Fn/SortBlock/C9057/Runs.lean').read()
CUTS = set(int(x, 16) for x in re.findall(r'0x[0-9a-f]+', src.split('def cutPcs')[1].split(']')[0]))


def args(a):
    s = L[a][1]
    return [x.strip() for x in s.split(',')] if s else []


def imm(s):
    return int(s, 0)


def parse_mem(arg):
    m = re.match(r'(-?0x[0-9a-f]+|-?\d+)\((\w+)\)', arg)
    return imm(m.group(1)), m.group(2)


def call_target(a):
    """`auipc ra, hi; jalr lo(ra)`: the callee."""
    op, _ = L[a - 4]
    assert op == 'auipc', hex(a)
    hi = imm(args(a - 4)[1])
    a0 = args(a)
    if len(a0) == 1 and '(' not in a0[0]:
        lo = 0
    else:
        lo, _ = parse_mem(a0[0]) if '(' in a0[0] else (imm(a0[1]), None)
    return (a - 4 + (hi << 12) + lo) & 0xffffffffffffffff


def slot_of(a, base):
    """Frame offset (from `frame = sp_entry - FS`) of a `ld`/`sd` at `a` with base register `base`
    and the instruction's offset, or None: `lui b, 0x3; sub b, s0, b` before it, or `s0` itself."""
    if base == 's0':
        return FS
    p = L.get(a - 4)
    q = L.get(a - 8)
    if p and p[0] == 'sub':
        ar = [x.strip() for x in p[1].split(',')]
        if ar[0] == base and ar[1] == 's0' and ar[2] == base and q and q[0] == 'lui' and \
                args(a - 8)[0] == base:
            return FS - (imm(args(a - 8)[1]) << 12)
    return None


# ------------------------------------------------------------------------------------- liveness
def ud(a):
    op, _ = L[a]
    ar = args(a)
    U = set()
    D = set()

    def r(x):
        return RN.get(x)
    if op in ('mv', 'addi', 'andi', 'xori', 'ori', 'slli', 'srli', 'srai', 'sltiu', 'not', 'neg',
              'seqz', 'snez', 'sext.w', 'addiw', 'slliw', 'srliw'):
        D.add(r(ar[0])); U.add(r(ar[1]))
    elif op in ('li', 'lui', 'auipc'):
        D.add(r(ar[0]))
    elif op in ('add', 'sub', 'and', 'or', 'xor', 'sltu', 'slt', 'mul', 'divu', 'sll', 'srl', 'subw',
                'addw', 'mulw', 'remu', 'sra'):
        D.add(r(ar[0])); U.add(r(ar[1])); U.add(r(ar[2]))
    elif op in ('ld', 'lbu', 'lw', 'lwu', 'lh', 'lhu', 'lb'):
        off, b = parse_mem(ar[1]); D.add(r(ar[0])); U.add(r(b))
        so = slot_of(a, b)
        if op == 'ld' and so is not None:
            U.add(('S', so + off))
    elif op in ('sd', 'sb', 'sw', 'sh'):
        off, b = parse_mem(ar[1]); U.add(r(ar[0])); U.add(r(b))
        so = slot_of(a, b)
        if op == 'sd' and so is not None:
            D.add(('S', so + off))
    elif op in ('beq', 'bne', 'bltu', 'bgeu', 'blt', 'bge'):
        U.add(r(ar[0])); U.add(r(ar[1]))
    elif op in ('beqz', 'bnez', 'bltz', 'bgez', 'blez', 'bgtz'):
        U.add(r(ar[0]))
    elif op == 'jalr':
        t = call_target(a)
        U.update([10, 11, 1] if t in (LT, SWAP) else [10, 11, 12, 13, 14, 15, 16, 17, 1])
        D.update(CALLER)
    elif op == 'jr':
        U.add(r(ar[0]))
    elif op == 'ret':
        U.update([1, 2] + SAVEDR)
    elif op in ('j', ''):
        pass
    else:
        U.add(('?', op))
    for s in (U, D):
        s.discard(0); s.discard(None)
    return U, D


def succs(a):
    op, _ = L[a]
    ar = args(a)
    if op == 'jr':
        return list(ARMS.values())
    if op == 'ret':
        return []
    if op == 'j':
        t = int(ar[0], 16)
        return [t] if t in L else []
    if op in ('beq', 'bne', 'blt', 'bge', 'bltu', 'bgeu'):
        return [x for x in (int(ar[2], 16), a + 4) if x in L]
    if op in ('beqz', 'bnez', 'bltz', 'bgez', 'blez', 'bgtz'):
        return [x for x in (int(ar[1], 16), a + 4) if x in L]
    return [a + 4] if a + 4 in L else []


live = {a: set() for a in order}
UD = {a: ud(a) for a in order}
changed = True
while changed:
    changed = False
    for a in reversed(order):
        out = set()
        for s in succs(a):
            out |= live[s]
        U, D = UD[a]
        new = (out - D) | U
        if new != live[a]:
            live[a] = new
            changed = True


# ------------------------------------------------------------------------------------- values
def lin(d, c=0):
    d = {k: v for k, v in d.items() if v}
    if not d:
        return ('c', c % 2 ** 64)
    return ('L', tuple(sorted(d.items())), c % 2 ** 64)


def asLin(v):
    if v[0] == 'c':
        return {}, v[1]
    if v[0] == 'L':
        return dict(v[1]), v[2]
    return None


def add(a, b, sgn=1):
    A = asLin(a); B = asLin(b)
    if A is None or B is None:
        return ('?',)
    d = dict(A[0])
    for k, v in B[0].items():
        d[k] = d.get(k, 0) + sgn * v
    return lin(d, A[1] + sgn * B[1])


def scale(a, q):
    A = asLin(a)
    if A is None:
        return ('?',)
    return lin({k: v * q for k, v in A[0].items()}, A[1] * q)


def C(v):
    return ('c', v % 2 ** 64)


FLAG = lin({'flag': 1}); CARRY = lin({'carry': 1})
NUMR = lin({'u': 1, 'R': 1})


# ------------------------------------------------------------------------------------- the run
def run_arm(n, regs0, slots0, report):
    """DFS of network `n` from the loop head; `report(pc, n, ph, regs, slots, sig, path)`."""
    net = NET[n]
    # state: pc, regs, slots, sig, jc (current pair), ph (last call outcome), path id
    start = (HEAD, dict(regs0), dict(slots0), tuple(range(8)), 0, ('inv', 0))
    stack = [start]
    pid = [0]
    seen = set()
    while stack:
        pc, regs, slots, sig, jc, ph = stack.pop()
        key = (pc, tuple(sorted(regs.items())), tuple(sorted(slots.items())), sig, jc, ph)
        if key in seen:
            continue
        seen.add(key)
        regs = dict(regs); slots = dict(slots); sig = list(sig)
        pid[0] += 1
        path = pid[0]
        first = pc == HEAD
        isret = pc != HEAD
        pending = []

        def resolve(kind):
            for p in pending:
                p['next'] = kind
            pending.clear()
        while True:
            if pc in CUTS | {TBL} | set(ARMS.values()) and not first:
                rec = report(pc, n, (jc, ph), regs, slots, tuple(sig), path)
                if not isret:
                    pending.append(rec)
                if pc == END:
                    resolve(('end',))
                    break
            first = False
            isret = False
            op, _ = L[pc]
            ar = args(pc)

            def g(r):
                return C(0) if r == 'zero' else regs.get(RN[r], ('?',))

            def s(r, v):
                if r != 'zero':
                    regs[RN[r]] = v
            nxt = pc + 4
            if op == 'mv':
                s(ar[0], g(ar[1]))
            elif op == 'li':
                s(ar[0], C(imm(ar[1])))
            elif op == 'lui':
                s(ar[0], C(imm(ar[1]) << 12))
            elif op == 'addi':
                s(ar[0], add(g(ar[1]), C(imm(ar[2]))))
            elif op == 'add':
                s(ar[0], add(g(ar[1]), g(ar[2])))
            elif op == 'sub':
                s(ar[0], add(g(ar[1]), g(ar[2]), -1))
            elif op == 'slli':
                s(ar[0], scale(g(ar[1]), 2 ** imm(ar[2])))
            elif op == 'sltu':
                a_, b_ = g(ar[1]), g(ar[2])
                if a_ == NUMR and b_ == lin({'D': 1}):
                    s(ar[0], FLAG)
                else:
                    raise Exception('sltu %x %s %s' % (pc, a_, b_))
            elif op == 'xori':
                v = g(ar[1])
                if v == FLAG and imm(ar[2]) == 1:
                    s(ar[0], CARRY)
                elif v[0] == 'c':
                    s(ar[0], C(v[1] ^ imm(ar[2])))
                else:
                    raise Exception('xori %x %s' % (pc, v))
            elif op == 'andi':
                v = g(ar[1])
                if imm(ar[2]) == 1 and v[0] == 'r':
                    s(ar[0], v)
                elif v[0] == 'c':
                    s(ar[0], C(v[1] & imm(ar[2])))
                else:
                    s(ar[0], ('?',))
            elif op in ('ld', 'sd'):
                off, b = parse_mem(ar[1])
                so = slot_of(pc, b)
                if so is not None:
                    if op == 'ld':
                        s(ar[0], slots.get(so + off, ('?',)))
                    else:
                        slots[so + off] = g(ar[0])
                elif op == 'ld' and pc == TBL:
                    s(ar[0], ('arm',))
                else:
                    raise Exception('non-frame %s %x' % (op, pc))
            elif op == 'auipc':
                s(ar[0], C(pc + (imm(ar[1]) << 12)))
            elif op == 'jr':
                assert g(ar[0]) == ('arm',), hex(pc)
                nxt = ARMS[n]
            elif op == 'jalr':
                t = call_target(pc)

                def idx(v):
                    A = asLin(v)
                    if A and A[0] == {'ptr': 1, 'd': 24} and A[1] % 24 == 0:
                        return A[1] // 24
                    raise Exception('call arg %x %s' % (pc, v))
                a0, a1 = idx(g('a0')), idx(g('a1'))
                kids = []
                if t == LT:
                    # lt(items[y], items[x]) first, lt(items[x], items[y]) second
                    if jc < len(net) and (a1, a0) == net[jc] and ph[0] != 'ret1':
                        resolve(('lt1',))
                        nph, njc = ('ret1', jc), jc
                    elif jc < len(net) and (a0, a1) == net[jc] and ph == ('ret1', jc):
                        resolve(('lt2',))
                        nph, njc = ('ret2', jc), jc
                    elif jc + 1 < len(net) and (a1, a0) == net[jc + 1] and ph in (('ret1', jc), ('ret2', jc)):
                        resolve(('skip',))
                        nph, njc = ('ret1', jc + 1), jc + 1
                    else:
                        raise Exception('lt pair %x %s jc=%d ph=%s' % (pc, (a0, a1), jc, ph))
                    for res in (0, 1):
                        kids.append((res, nph, njc, list(sig)))
                elif t == SWAP:
                    x, y = net[jc]
                    assert (a0, a1) == (x, y) and ph[0] in ('ret1', 'ret2'), (hex(pc), a0, a1, jc, ph)
                    resolve(('swap',))
                    sg2 = list(sig)
                    sg2[x], sg2[y] = sg2[y], sg2[x]
                    kids.append((None, ('swd', jc), jc + 1, sg2))
                else:
                    raise Exception('callee %x %x' % (pc, t))
                for r in CALLER:
                    regs[r] = ('?',)
                regs[1] = C(pc + 4)
                for res, nph, njc, sg2 in kids:
                    r2 = dict(regs)
                    if res is not None:
                        r2[10] = ('r', res)
                    stack.append((pc + 4, r2, dict(slots), tuple(sg2), njc, nph))
                break
            elif op in ('beqz', 'bnez'):
                v = g(ar[0]); t = int(ar[1], 16)
                if v[0] in ('r', 'c'):
                    z = v[1] == 0
                else:
                    raise Exception('branch on %s at %x' % (v, pc))
                nxt = t if (z == (op == 'beqz')) else pc + 4
            elif op in ('bne', 'beq', 'bltu', 'bgeu'):
                a_, b_ = g(ar[0]), g(ar[1]); t = int(ar[2], 16)
                if pc == 0x8006bac8:
                    nxt = pc + 4  # `S + carry - 4 ≤ 4`
                elif a_[0] == 'c' and b_[0] == 'c':
                    x, y = a_[1], b_[1]
                    cnd = {'bne': x != y, 'beq': x == y, 'bltu': x < y, 'bgeu': x >= y}[op]
                    nxt = t if cnd else pc + 4
                else:
                    raise Exception('cmp branch %x %s %s' % (pc, a_, b_))
            elif op == 'j':
                nxt = int(ar[0], 16)
            else:
                raise Exception('op %s at %x' % (op, pc))
            pc = nxt


def F(off):
    """A frame slot by the `ld`/`sd` offset of the `lui 0x3` pattern."""
    return FS - 0x3000 + off


regs0 = {8: lin({'fp': 1}), 2: lin({'fp': 1}, -FS), 18: lin({'d': 1}), 10: lin({'u': 1}),
         24: lin({'S': 1}), 22: lin({'D': 1})}
slots0 = {F(-0x2c8): lin({'len': 1}), F(-0x2b0): lin({'R': 1}), F(-0x2b8): lin({'D': 1}),
          F(-0x2c0): lin({'S': 1}), F(-0x238): lin({'ptr': 1})}

visits = collections.defaultdict(list)


def report(pc, n, st, regs, slots, sig, path):
    rec = dict(n=n, st=st, regs=dict(regs), slots=dict(slots), sig=sig, path=path, next=None)
    visits[pc].append(rec)
    return rec


VPK = os.path.join(W, 'visits9057.pkl')
if os.path.exists(VPK) and '--rerun' not in sys.argv:
    visits = pickle.load(open(VPK, 'rb'))
else:
    for n in (4, 5, 6, 7, 8):
        run_arm(n, regs0, slots0, report)
    pickle.dump(visits, open(VPK, 'wb'))


# ------------------------------------------------------------------------------------- forms
def nt(v):
    if v[0] == 'c':
        return ('c', v[1])
    if v[0] == 'ord':
        return v
    if v[0] in ('px', 'py'):
        return (v[0],)
    if v[0] == 'L':
        d = dict(v[1]); c = v[2]
        if d == {'ptr': 1}:
            return ('ptrc', c)
        if d == {'ptr': 1, 'd': 24}:
            return ('item', c // 24, c % 24)
        for k, t in (('len', 'ln'), ('D', 'dD'), ('S', 'dS'), ('R', 'dR'), ('d', 'dc'), ('u', 'nm'),
                     ('flag', 'flag'), ('carry', 'carry')):
            if d == {k: 1} and c == 0:
                return (t,)
        if d == {'u': 1, 'R': 1} and c == 0:
            return ('numR',)
        if d == {'d': 24} and c == 0:
            return ('dE',)
        if d == {'S': 8, 'carry': 8} and c == 0x801103f0 - 32:
            return ('tbl',)
    return ('BAD', v)


def phase(rec):
    """The cut's phase at a visit."""
    jc, ph = rec['st']
    kind = ph[0]
    if kind == 'inv':
        return ('inv', 0)
    if kind == 'net':
        return ('net', jc)
    if kind == 'swd':
        # the return of pair `ph[1]`'s swap call: it is known exchanged; later cuts: `net`
        return ph if rec['next'] is None else ('net', jc)
    nx = rec['next']
    if nx is None:  # a return cut: the call's outcome
        return ph
    if nx[0] in ('lt1',):
        raise Exception('lt1 after %s' % (ph,))
    if nx[0] == 'lt2':
        return ('pre2', jc)
    if nx[0] == 'swap':
        return ('presw', jc)
    return ('net', jc + 1)  # skip / end


def describe(vals, pref):
    vs = set(v for v, _, _ in vals)
    if pref and all(v[0] == 'c' for v in vs):
        for p in range(8):
            if all(v[1] == sig[p] for v, sig, _ in vals):
                return ('ord', p)
    if len(vs) == 1:
        return list(vs)[0]
    # the last pair's elements of each network (shared cuts)
    for k, which in (('px', 0), ('py', 1)):
        ok = True
        for v, _, (n, j) in vals:
            A = asLin(v)
            if not (A and A[0] == {'ptr': 1, 'd': 24} and A[1] == 24 * NET[n][j][which]):
                ok = False
        if ok:
            return (k,)
    return ('MULTI',)


out = {}
for pc in sorted(visits):
    vs = visits[pc]
    ns = set(v['n'] for v in vs)
    phs = set()
    for v in vs:
        p = phase(v)
        v['ph'] = p
        # absolute pair index -> last-pair marker when shared
        phs.add(p)
    shared = len(ns) > 1
    if shared:
        if pc == END:
            ph = ('inv', 1)
        elif pc in (HEAD, TBL):
            ph = ('inv', 0)
        else:
            kinds = set(p[0] for p in phs)
            assert len(kinds) == 1, (hex(pc), phs)
            kind = kinds.pop()
            assert all(v['ph'][1] == len(NET[v['n']]) - 1 for v in vs), (hex(pc), phs)
            ph = (kind, 'last')
        n = 0
    else:
        n = ns.pop()
        if pc == END:
            ph = ('inv', 1)
        else:
            assert len(phs) == 1, (hex(pc), phs)
            ph = phs.pop()
    if pc in (HEAD, TBL):
        ph = ('inv', 0)
        n = 0
    if pc in ARMS.values():
        ph = ('net', 0)
    lv = live[pc]
    skip = {2, 8}
    if ph[0] in ('ret1', 'ret2'):
        skip |= {10}
    regs = {}
    bad = []
    for r in sorted(x for x in lv if isinstance(x, int)):
        if r in skip:
            continue
        d = describe([(v['regs'].get(r, ('?',)), v['sig'], (v['n'], v['ph'][1] if v['ph'][0] != 'inv' else 0))
                      for v in vs], ph[0] not in ('inv',))
        if d == ('?',):
            continue  # live only by the pass's conservative call uses: not asserted
        t = nt(d)
        if t[0] == 'BAD':
            bad.append((r, d))
        regs[r] = t
    slots = {}
    for s in sorted(x[1] for x in lv if isinstance(x, tuple) and x[0] == 'S'):
        d = describe([(v['slots'].get(s, ('?',)), v['sig'], (v['n'], 0)) for v in vs], ph[0] not in ('inv',))
        if d == ('?',):
            continue  # live only through untracked writes (`memset`/`memcpy` of frame buffers)
        t = nt(d)
        if t[0] == 'BAD':
            bad.append(('slot', s, d))
        slots[s] = t
    out[pc] = dict(n=n, ph=ph, regs=regs, slots=slots, bad=bad, visits=len(vs))

# the loop head: the values the entry and the range's end set
out[HEAD] = dict(n=0, ph=('inv', 0), visits=0, bad=[],
                 regs={r: nt(v) for r, v in regs0.items() if r in live[HEAD] and r not in (2, 8)},
                 slots={s: nt(v) for s, v in slots0.items() if ('S', s) in live[HEAD]})

pickle.dump(out, open(os.path.join(W, 'forms9057.pkl'), 'wb'))
for pc, d in sorted(out.items()):
    print(hex(pc), d['n'], d['ph'], 'visits', d['visits'], 'BAD' if d['bad'] else '', d['bad'] or '')
print(len(out), 'cuts')
if '-v' in sys.argv:
    for pc, d in sorted(out.items()):
        print(hex(pc), d['regs'], d['slots'])
