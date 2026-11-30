"""Upgrade probe (plan S32 step 4): classify each old target function against a new build.

`zmap upgrade classify --old <map> --new <map>` matches functions by `key`, their full ELF
symbol name. The key is read here from each map's ELF symbol table (whole name, spaces
included), not from the map. A key without compiler-made ids is matched exactly (or to an alias
of the new function). A key with ids (`__anon_N`, `__struct_N`, ... anywhere in the name, or an
LLVM `.N` suffix) is matched, one to one, to an instance of the same stem with the closest
instruction sequence (multiset Jaccard of mnemonic 3-grams, so register allocation and address
changes do not count; greedy best pair first, ties to the lower entries).

Instructions are masked as follows: a branch or `jal` target, and the address an `auipc` pair
forms, become the entry offset when inside the function, `@<stem>+<off>` when inside another
function, and `ADDR` otherwise (data). Each matched old target function gets one class:

- A, moved only: same masked instruction sequence and same CFG in entry offsets; call targets
  have the same stems;
- B, same shape: same mnemonic sequence and the same blocks, edges, loops and call sites in entry
  offsets (call targets by stem); only registers, stack offsets or constants differ;
- C, changed: anything else;
- D, gone: no match.

Cut points of B and C functions are carried across by an alignment of the two mnemonic
sequences (difflib). An old cut keeps its offset when it aligns to a new cut at the same offset
from the entry, and keeps its role label (cut kind and ordinal among the function's cuts of that
kind, in address order) when it aligns to a new cut with the same label.
"""
import bisect
import difflib
import json
import os
import re
import sys
from collections import Counter, defaultdict

from . import elfread, merge

IDS = re.compile(r'__(?:anon|struct|union|enum|opaque)_\d+')
SUFFIX = re.compile(r'\.\d+$')
MEM = re.compile(r'^(-?(?:0x)?[0-9a-f]+)\((\w+)\)$')
STORES = {'sb', 'sh', 'sw', 'sd'}
CALLEE_SAVED = re.compile(r'^s\d+$')
CLASSES = ('A', 'B', 'C', 'D')


def stem(key):
    return SUFFIX.sub('', IDS.sub('__#', key))


def has_ids(key):
    return stem(key) != key


def elf_symbols(elf):
    """entry -> [(size, full name)] of every FUNC symbol with nonzero size."""
    out = defaultdict(list)
    for line in elfread.tool('llvm-readelf', '-sW', elf).splitlines():
        parts = line.split(None, 7)
        if len(parts) == 8 and parts[3] == 'FUNC' and int(parts[2], 0):
            out[int(parts[1], 16)].append((int(parts[2], 0), parts[7]))
    return out


def keys_of(symbols):
    """entry -> (key, aliases): the longest symbol wins, then the name (as `zmap build`)."""
    out = {}
    for entry, syms in symbols.items():
        syms = sorted(syms, key=lambda t: (-t[0], t[1]))
        out[entry] = (syms[0][1], [n for _, n in syms[1:]])
    return out


class Fn:
    __slots__ = ('rec', 'key', 'aliases', 'stem', 'insns', 'tokens', 'mns', 'shape', 'grams')

    def __init__(self, rec, key, aliases):
        self.rec, self.key, self.aliases, self.stem = rec, key, aliases, stem(key)


class Image:
    """One map with its ELF: function records with keys, instructions and masked tokens."""

    def __init__(self, m, symbols, insns):
        keys = keys_of(symbols)
        self.map = m
        self.fns = []
        for rec in m['functions']:
            key, aliases = keys.get(rec['entry'], (rec['name'], rec.get('aliases') or []))
            self.fns.append(Fn(rec, key, aliases))
        self.by_id = {f.rec['id']: f for f in self.fns}
        order = sorted(self.fns, key=lambda f: f.rec['entry'])
        self._entries = [f.rec['entry'] for f in order]
        self._order = order
        for f in self.fns:
            e, n = f.rec['entry'], f.rec['size']
            f.insns = [insns[pc] for pc in sorted(pc for pc in range(e, e + n, 2) if pc in insns)]
            f.tokens = masked_tokens(f, self)
            f.mns = [i.mn for i in f.insns]
            f.shape = shape(f, self)
            f.grams = Counter(zip(f.mns, f.mns[1:], f.mns[2:])) if len(f.mns) > 2 \
                else Counter([tuple(f.mns)])

    def place(self, pc, fn):
        """A code or data address as a build-independent label."""
        e = fn.rec['entry']
        if e <= pc < e + fn.rec['size']:
            return f'L{pc - e:x}'
        i = bisect.bisect_right(self._entries, pc) - 1
        if i >= 0:
            g = self._order[i]
            if pc < g.rec['entry'] + g.rec['size']:
                return f'@{g.stem}+{pc - g.rec["entry"]:x}'
        return 'ADDR'


def _after(ins, hi):
    """The auipc register values after `ins`, given those before it."""
    if ins.mn in ('jal', 'jalr', 'c.jr', 'c.jalr', 'c.j', 'c.jal'):
        if ins.mn in ('c.jr', 'c.j') or ins.ops[0] == 'zero':
            return {}
        return {r: v for r, v in hi.items() if CALLEE_SAVED.match(r) and r != ins.ops[0]}
    if ins.mn == 'auipc':
        imm = int(ins.ops[1], 0)
        imm -= (imm & 0x80000) << 1  # the 20-bit field is signed
        return {**hi, ins.ops[0]: (ins.pc + (imm << 12)) & 0xffffffffffffffff}
    if ins.ops and ins.mn not in STORES and ins.mn not in elfread.BRANCHES and ins.ops[0] in hi:
        return {r: v for r, v in hi.items() if r != ins.ops[0]}
    return hi


def _block_entry_states(fn):
    """block start -> auipc register values on entry: forward dataflow over the CFG, meeting
    predecessors by keeping the registers on which all agree."""
    starts = sorted(b['start'] for b in fn.rec['blocks'])
    body = defaultdict(list)
    for ins in fn.insns:
        i = bisect.bisect_right(starts, ins.pc) - 1
        if i >= 0:
            body[starts[i]].append(ins)
    preds, succs = defaultdict(list), defaultdict(list)
    for e in fn.rec['edges']:
        preds[e['to']].append(e['from'])
        succs[e['from']].append(e['to'])
    state_in, state_out = {fn.rec['entry']: {}}, {}
    work = list(starts)
    while work:
        b = work.pop(0)
        if b != fn.rec['entry']:
            outs = [state_out[p] for p in preds[b] if p in state_out]
            if not outs:
                continue
            state_in[b] = {r: v for r, v in outs[0].items() if all(o.get(r) == v for o in outs[1:])}
        hi = state_in[b]
        for ins in body[b]:
            hi = _after(ins, hi)
        if state_out.get(b) != hi:
            state_out[b] = hi
            work += [s for s in succs[b] if s not in work]
    return starts, state_in


def masked_tokens(fn, image):
    """Instruction tokens with branch targets and `auipc`-formed addresses replaced by labels.

    The value an `auipc` puts in a register is followed through the CFG (`_block_entry_states`);
    it is forgotten after an unconditional jump, for caller-saved registers at a call, and when
    the register is written."""
    starts, entry_states = _block_entry_states(fn)
    starts = set(starts)
    out = []
    hi = {}
    for ins in fn.insns:
        if ins.pc in starts:
            hi = entry_states.get(ins.pc, {})
        ops = list(ins.ops)
        if ins.target is not None:
            ops[-1] = image.place(ins.target, fn)
        elif ins.mn == 'auipc':
            ops[-1] = 'HI'
        else:
            for k, op in enumerate(ops):
                m = MEM.match(op)
                if m and m.group(2) in hi:
                    ops[k] = f'{image.place(hi[m.group(2)] + int(m.group(1), 0), fn)}({m.group(2)})'
            if ins.mn == 'addi' and len(ops) == 3 and ops[1] in hi:
                ops[2] = image.place(hi[ops[1]] + int(ops[2], 0), fn)
        out.append(f'{ins.mn} {",".join(ops)}')
        hi = _after(ins, hi)
    return out


def shape(fn, image):
    r, e = fn.rec, fn.rec['entry']

    def tgt(fid):
        g = image.by_id.get(fid)
        return g.stem if g else fid
    return (
        tuple((b['start'] - e, b['end'] - e, b['kind'], tuple(sorted(s - e for s in b['succ'])))
              for b in r['blocks']),
        tuple(sorted((x['from'] - e, x['to'] - e, x['kind']) for x in r['edges'])),
        tuple(sorted((lp['head'] - e, tuple(sorted(p - e for p in lp['body']))) for lp in r['loops'])),
        tuple(sorted((c['site'] - e, c['kind'], tuple(sorted(tgt(t) for t in c['targets'])))
                     for c in r['calls'])),
    )


def similarity(a, b):
    inter = sum((a.grams & b.grams).values())
    union = sum((a.grams | b.grams).values())
    return inter / union if union else 1.0


def match(old, new):
    """old Fn id -> (new Fn, similarity) for every old function with a match."""
    pairs = {}
    exact = {}
    for g in new.fns:
        for name in [g.key, *g.aliases]:
            exact.setdefault(name, g)
    taken = set()
    for f in old.fns:
        if not has_ids(f.key):
            g = exact.get(f.key) or next((exact[a] for a in f.aliases if a in exact), None)
            if g is not None and not has_ids(g.key) and g.rec['id'] not in taken:
                pairs[f.rec['id']] = (g, None)
                taken.add(g.rec['id'])
    groups_old, groups_new = defaultdict(list), defaultdict(list)
    for f in old.fns:
        if has_ids(f.key):
            groups_old[f.stem].append(f)
    for g in new.fns:
        if has_ids(g.key) and g.rec['id'] not in taken:
            groups_new[g.stem].append(g)
    for s, fs in groups_old.items():
        cands = sorted(((similarity(f, g), -abs(f.rec['n_instr'] - g.rec['n_instr']), f, g)
                        for f in fs for g in groups_new.get(s, ())),
                       key=lambda t: (-t[0], -t[1], t[2].rec['entry'], t[3].rec['entry']))
        for sim, _, f, g in cands:
            if f.rec['id'] not in pairs and g.rec['id'] not in taken:
                pairs[f.rec['id']] = (g, sim)
                taken.add(g.rec['id'])
    return pairs


def classify_pair(f, g):
    if f.shape == g.shape and f.tokens == g.tokens:
        return 'A'
    if f.shape == g.shape and f.mns == g.mns:
        return 'B'
    return 'C'


def roles(fn):
    """pc -> (kind, ordinal among the function's cuts of that kind in address order)."""
    seen, out = Counter(), {}
    for c in sorted(fn.rec['cuts'], key=lambda c: c['pc']):
        out[c['pc']] = (c['why'], seen[c['why']])
        seen[c['why']] += 1
    return out


def carry_cuts(f, g):
    """For each old cut: (aligned to a new cut, same offset, same role label)."""
    if f.mns == g.mns:
        align = {i: i for i in range(len(f.mns))}
    else:
        sm = difflib.SequenceMatcher(None, f.mns, g.mns, autojunk=False)
        align = {}
        for a, b, n in sm.get_matching_blocks():
            for k in range(n):
                align[a + k] = b + k
        align[0] = 0  # entries correspond
    index = {ins.pc: k for k, ins in enumerate(f.insns)}
    old_roles, new_roles = roles(f), roles(g)
    fe, ge = f.rec['entry'], g.rec['entry']
    out = []
    for c in f.rec['cuts']:
        j = align.get(index.get(c['pc']))
        pc = g.insns[j].pc if j is not None else None
        hit = pc in new_roles
        out.append((hit, hit and pc - ge == c['pc'] - fe,
                    hit and new_roles[pc] == old_roles[c['pc']]))
    return out


def classify(old, new):
    """The S32 class report of the old map's target functions against the new map."""
    pairs = match(old, new)
    matched_new = {g.rec['id'] for g, _ in pairs.values()}
    rows = []
    for f in old.fns:
        if f.rec.get('set') != 'target':
            continue
        g, sim = pairs.get(f.rec['id'], (None, None))
        cls = classify_pair(f, g) if g is not None else 'D'
        row = {'id': f.rec['id'], 'key': f.key, 'state': f.rec.get('state'),
               'cuts': len(f.rec['cuts']), 'n_instr': f.rec['n_instr'], 'class': cls,
               'new_id': g.rec['id'] if g else None, 'new_key': g.key if g else None,
               'new_set': g.rec.get('set') if g else None,
               'new_n_instr': g.rec['n_instr'] if g else None,
               'similarity': None if sim is None else round(sim, 4)}
        if cls in ('B', 'C'):
            carried = carry_cuts(f, g)
            row['cuts_aligned'] = sum(h for h, _, _ in carried)
            row['cuts_same_offset'] = sum(o for _, o, _ in carried)
            row['cuts_same_role'] = sum(r for _, _, r in carried)
        rows.append(row)
    from_target = {r['new_id'] for r in rows}
    new_targets = [{'id': g.rec['id'], 'key': g.key, 'n_instr': g.rec['n_instr'],
                    'cuts': len(g.rec['cuts']),
                    'was': 'non-target' if g.rec['id'] in matched_new else 'absent'}
                   for g in new.fns
                   if g.rec.get('set') == 'target' and g.rec['id'] not in from_target]
    return {'schema': 'zmap.upgrade.v1', 'old_elf_sha256': old.map.get('elf_sha256'),
            'new_elf_sha256': new.map.get('elf_sha256'),
            'summary': {'proved': summarise([r for r in rows if r['state'] in merge.PROVED]),
                        'target': summarise(rows)},
            'new_targets': new_targets, 'functions': rows}


def summarise(rows):
    out = {}
    for c in CLASSES:
        rs = [r for r in rows if r['class'] == c]
        out[c] = {'functions': len(rs), 'cuts': sum(r['cuts'] for r in rs)}
        if c in ('B', 'C'):
            for k in ('cuts_aligned', 'cuts_same_offset', 'cuts_same_role'):
                out[c][k] = sum(r[k] for r in rs)
    return out


def pct(n, d):
    return f'{100 * n / d:.1f}%' if d else '-'


def render(rep, title):
    lines = [f'# {title}', '',
             f'old ELF `{rep["old_elf_sha256"][:16]}`, new ELF `{rep["new_elf_sha256"][:16]}`', '']
    for name, label in (('proved', 'Functions with proofs (closed or closed on assumptions)'),
                        ('target', 'Whole target')):
        s = rep['summary'][name]
        nf = sum(s[c]['functions'] for c in CLASSES)
        nc = sum(s[c]['cuts'] for c in CLASSES)
        lines += [f'## {label}: {nf} functions, {nc} cut points', '',
                  '| Class | Functions | Cut points | Cuts aligned to a cut | Same offset '
                  '| Same role label |',
                  '|---|---|---|---|---|---|']
        for c in CLASSES:
            x = s[c]
            extra = ' | '.join(f'{x[k]} ({pct(x[k], x["cuts"])})' for k in
                               ('cuts_aligned', 'cuts_same_offset', 'cuts_same_role')) \
                if c in ('B', 'C') else ' |  | '
            lines.append(f'| {c} | {x["functions"]} | {x["cuts"]} ({pct(x["cuts"], nc)}) | {extra} |')
        lines.append('')
    proof_rows = [r for r in rep['functions'] if r['state'] in merge.PROVED + ('in-proof',)]
    lines += ['## Functions with proof text', '',
              '| Function | State | Cuts | Class | New instr / old | Aligned | Same offset '
              '| Same role |',
              '|---|---|---|---|---|---|---|---|']
    for r in sorted(proof_rows, key=lambda r: (r['class'], r['key'])):
        lines.append(f'| `{r["key"]}` | {r["state"]} | {r["cuts"]} | {r["class"]} | '
                     f'{r["new_n_instr"] or "-"} / {r["n_instr"]} | {r.get("cuts_aligned", "")} | '
                     f'{r.get("cuts_same_offset", "")} | {r.get("cuts_same_role", "")} |')
    nt = rep['new_targets']
    lines += ['', f'## New target functions: {len(nt)}', '']
    lines += [f'- `{t["key"]}` ({t["n_instr"]} instructions, {t["cuts"]} cuts; old: {t["was"]})'
              for t in sorted(nt, key=lambda t: t['key'])]
    return '\n'.join(lines) + '\n'


def load_image(path, elf, load):
    m = load(path)
    if elf is None:
        elf = os.path.join(os.path.dirname(os.path.abspath(path)), 'zesu-zisk.elf')
    digest = elfread.sha256(elf)
    if digest != m.get('elf_sha256'):
        sys.exit(f'zmap: {elf} has sha256 {digest}; {path} is for {m.get("elf_sha256")}')
    return Image(m, elf_symbols(elf), elfread.disassemble(elf))


def register(sub, package, load):
    up = sub.add_parser('upgrade', help='upgrade probe (S32)')
    usub = up.add_subparsers(dest='upgrade_cmd', required=True)
    cl = usub.add_parser('classify', help='class A/B/C/D of each old target function')
    cl.add_argument('--old', default=os.path.join(package, 'map', 'map.json'),
                    help='old map (map.json gives proof states)')
    cl.add_argument('--new', required=True, help='new static map')
    cl.add_argument('--old-elf', help='default: zesu-zisk.elf beside --old')
    cl.add_argument('--new-elf', help='default: zesu-zisk.elf beside --new')
    cl.add_argument('--out', help='JSON report')
    cl.add_argument('--md', help='Markdown tables')
    cl.add_argument('--title', default='Upgrade classes')

    def go(a):
        rep = classify(load_image(a.old, a.old_elf, load), load_image(a.new, a.new_elf, load))
        text = render(rep, a.title)
        if a.out:
            with open(a.out, 'w') as f:
                json.dump(rep, f, indent=1)
                f.write('\n')
        if a.md:
            with open(a.md, 'w') as f:
                f.write(text)
        print(text, end='')
    cl.set_defaults(func=go)
