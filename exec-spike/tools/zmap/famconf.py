"""Family configurations from variable locations (programme plan S27 step 1).

A family library (`ZesuExec/Fn/<Family>/`, rule 16) states its cut assertions over the source
function's logical variables (`as`, `ae`, `mid`, `curr`, `size`, the elements `el G e`); each
compiled copy supplies the machine half: which register or frame slot holds which of them at each
of its cut points. This module writes that half from the S23 table (`map/varloc/<id>.json`)
instead of by hand:

    python3 -m zmap.famconf --spec ZesuExec/Fn/<Family>/C<n>/famconf.json [--check]

The spec names the copy by its ELF symbol (`key`) and each cut point as `[key, "0x<off>"]`, the
offset from that symbol (plan S31 step 6; `load_spec` resolves both through `map/map.json`), its
Lean namespace, frame size and cut points, and per cut the
entries written by hand (`hand_regs`, `hand_slots`: what the table does not supply, each with its
reason) and the table entries Lean rejected (`drop`, with the reason). For each cut the module
emits `gR_<cut>` (register equations) and `gS_<cut>` (frame slots) as `List (Nat × Word)` into
`Gen.lean` next to the spec, each entry commented with its source, and prints the counts.

The table is untrusted (rule 17): an entry enters only as Lean text, and the copy's leaves prove
it at every cut they reach. `VOCAB` maps a source variable piece of the family (inline-frame
chain without `__anon_…` suffixes, name, byte offset of the piece) to its Lean term; variables or
pieces outside it (`reverse.i`, `swap.tmp`, computed `expr` locations, the argument pointers
`A_arg`/`B_arg` that `Pre` already reads) are not generated.
"""
import argparse
import json
import os
import re
import sys

from . import names, varloc

PACKAGE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

U256 = {8 * k: f'leWord (el G {{e}}) {8 * k}' for k in range(4)}

# Lean terms of the family's source variables: (frame chain, name) -> {piece byte offset: term}.
# `{e}` in an element term is the element index of that variable.
VOCAB = {
    'sort.block.mergeInPlace': {
        ('mergeInPlace', 'A'): {0: 'w as', 8: 'w ae'},
        ('mergeInPlace', 'B'): {0: 'w ae', 8: 'w (bE m)'},
        ('mergeInPlace', 'mid'): {0: 'w mid'},
        ('mergeInPlace/rotate', 'amount'): {0: 'w (ae - as)'},
        ('mergeInPlace/binaryFirst', 'curr'): {0: 'w curr'},
        ('mergeInPlace/binaryFirst', 'size'): {0: 'w size'},
        ('mergeInPlace/binaryFirst', 'value'): {k: t.format(e='as') for k, t in U256.items()},
        ('mergeInPlace/binaryFirst', 'mid_item'):
            {k: t.format(e='(curr + size / 2)') for k, t in U256.items()},
        ('mergeInPlace/binaryLast', 'curr'): {0: 'w curr'},
        ('mergeInPlace/binaryLast', 'size'): {0: 'w size'},
        ('mergeInPlace/binaryLast', 'value'): {k: t.format(e='as') for k, t in U256.items()},
        ('mergeInPlace/binaryLast', 'mid_item'):
            {k: t.format(e='(curr + size / 2)') for k, t in U256.items()},
    },
}

# Binders of a generated definition, in this order, when its entries mention them.
BINDERS = [('m', 'Machine'), ('G', 'Nat → Nat → Byte'), ('as', 'Nat'), ('ae', 'Nat'),
           ('mid', 'Nat'), ('curr', 'Nat'), ('size', 'Nat'), ('i', 'Nat')]


def chain(t, fi):
    """`mergeInPlace/binaryFirst/…` of inline frame `fi`, `__anon_…` suffixes removed."""
    out = []
    while fi is not None:
        f = t['frames'][fi]
        out.append(re.sub(r'__anon_\d+$', '', f['short']))
        fi = f['parent']
    return '/'.join(reversed(out))


def pieces(loc):
    """[(byte offset, piece)] of a location row."""
    off, out = 0, []
    for p in loc[4]:
        out.append((off, p))
        off += p[1] or 0
    return out


def proposals(t, pc, fs, vocab, phase=None):
    """Table entries at `pc`: ([(reg, term, why)], [(slot, term, why)], unmapped texts, phase
    overrides used). `phase` maps `chain.name+offset` to the term this cut uses instead of the
    family's (a source variable whose value is not the family default here, e.g. `size` after
    `size /= 2`)."""
    regs, slots, unmapped, used = [], [], [], set()
    phase = phase or {}
    lab = varloc.labels(t)
    seen = set()
    for vi, li in varloc.at(t, pc):
        if li < 0:
            continue
        v, loc = t['vars'][vi], t['vars'][vi]['locs'][li]
        key = (chain(t, v['frame']), v['name'])
        terms = vocab.get(key)
        for off, p in pieces(loc):
            src = f'{key[0]}.{key[1]}+{off}'
            why = f'{lab[vi]} = {src}: {loc[3]}'
            term = terms.get(off) if terms else None
            if src in phase:
                term = phase[src]
                used.add(src)
                why += ' (term from the spec)'
            if p[0] in ('undef', 'const'):
                continue
            if term is None:
                unmapped.append(why)
                continue
            if p[0] == 'reg' and 0 < p[2] < 32:
                kind, k = 'reg', p[2]
            elif p[0] == 'mem' and p[2] == t['frame_base']:
                kind, k = 'slot', fs + p[3]
            elif p[0] == 'mem' and p[2] == 2:
                kind, k = 'slot', p[3]
            else:
                unmapped.append(why)
                continue
            if (kind, k, term) in seen:
                continue
            seen.add((kind, k, term))
            (regs if kind == 'reg' else slots).append((k, term, why))
    return regs, slots, unmapped, used


def binders(texts):
    words = set(re.findall(r'[A-Za-z_][A-Za-z_0-9]*', ' '.join(texts)))
    return ' '.join(f'({n} : {ty})' for n, ty in BINDERS if n in words)


def lean_list(name, rows, doc):
    """A `def name … : List (Nat × Word)` over rows [(key, term, comment)]."""
    head = f'/-- {doc} -/\ndef {name} {binders([r[1] for r in rows])}'.rstrip()
    if not rows:
        return f'{head} : List (Nat × Word) := []'
    body = []
    for k, (key, term, note) in enumerate(rows):
        sep = '[' if k == 0 else ','
        body.append(f'  {sep} ({key:#x}, {term})  -- {note}')
    return f'{head} : List (Nat × Word) :=\n' + '\n'.join(body) + '\n  ]'


def build(spec, t):
    """(Lean text, report dict)."""
    vocab = VOCAB[spec['family']]
    fs = spec['fs']
    defs, report = [], {'fn': spec['fn'], 'cuts': {}, 'generated': 0, 'kept': 0, 'dropped': 0,
                        'hand': 0, 'phase': 0, 'unmapped': 0}
    for name, c in spec['cuts'].items():
        pc = c['pc']
        regs, slots, unmapped, used = proposals(t, pc, fs, vocab, c.get('phase'))
        unused = set(c.get('phase', {})) - used
        if unused:
            raise ValueError(f'{name}: phase terms for variables not located here: {sorted(unused)}')
        drop = {(d[0], d[1]): d[2] for d in c.get('drop', [])}
        rows = {'reg': [], 'slot': []}
        kept_n = dropped_n = 0
        for kind, gen in (('reg', regs), ('slot', slots)):
            for key, term, why in gen:
                if (kind, key) in drop:
                    dropped_n += 1
                    continue
                kept_n += 1
                rows[kind].append((key, term, f'DWARF: {why}'))
        hand = [('reg', r) for r in c.get('hand_regs', [])] + \
               [('slot', s) for s in c.get('hand_slots', [])]
        for kind, (key, term, why) in hand:
            rows[kind].append((key, term, f'hand: {why}'))
        defs.append(lean_list(f'gR_{name}', rows['reg'], f'`{name}` ({pc:#x}): registers.'))
        defs.append(lean_list(f'gS_{name}', rows['slot'], f'`{name}` ({pc:#x}): frame slots.'))
        report['cuts'][name] = {'pc': pc, 'generated': kept_n + dropped_n, 'kept': kept_n,
                                'dropped': dropped_n, 'hand': len(hand), 'phase': len(used),
                                'unmapped': len(unmapped)}
        report['generated'] += kept_n + dropped_n
        report['kept'] += kept_n
        report['dropped'] += dropped_n
        report['hand'] += len(hand)
        report['phase'] += len(used)
        report['unmapped'] += len(unmapped)
    common = spec.get('common_slots', [])
    if common:
        defs.insert(0, lean_list('gS_common', [(k, term, f'hand: {why}') for k, term, why in common],
                                 'Every cut after the prologue: frame slots.'))
        report['hand'] += len(common)
    hdr = (f'-- Generated by `python3 -m zmap.famconf --spec {spec["_path"]}` from '
           f'map/varloc/{spec["fn"]}.json. Do not edit.\n'
           + ''.join(f'import {i}\n' for i in spec['imports'])
           + f'\n/-!\n# `{t["name"]}`: register and slot equations per cut point (plan S27)\n\n'
           f'Entries marked `DWARF` come from the S23 table (proposals, rule 17: the leaves prove '
           f'them; `term from the spec` marks a located variable whose Lean term the spec sets '
           f'for this cut); entries marked `hand` were written where the table has none. Table '
           f'entries: {report["generated"]} generated, {report["dropped"]} rejected by Lean '
           f'(listed in the spec), {report["kept"]} used, {report["phase"]} of them with a term '
           f'from the spec; {report["hand"]} written by hand.\n-/\n\n'
           f'namespace {spec["namespace"]}\nopen ZesuExec ZesuExec.Fn.MergeInPlace\n\n')
    return hdr + '\n\n'.join(defs) + f'\n\nend {spec["namespace"]}\n', report


def load_spec(path, m=None):
    """The spec with `fn` (the map id) and each cut's `pc` (an address) resolved from `key` and
    the `[key, "0x<off>"]` pairs through the map `m` (default `map/map.json`)."""
    with open(path) as fh:
        spec = json.load(fh)
    by_key = {f['key']: f for f in (m or names.load_map(PACKAGE))['functions']}
    spec['fn'] = by_key[spec['key']]['id']
    for c in spec['cuts'].values():
        key, off = c['pc']
        c['pc'] = by_key[key]['entry'] + int(off, 16)
    spec['_path'] = os.path.relpath(os.path.abspath(path), PACKAGE)
    return spec


def main(argv=None):
    p = argparse.ArgumentParser(prog='zmap.famconf', description=__doc__.split('\n\n')[0])
    p.add_argument('--spec', required=True)
    p.add_argument('--varloc', default=os.path.join(PACKAGE, 'map', 'varloc'))
    p.add_argument('--check', action='store_true', help='fail if Gen.lean differs')
    a = p.parse_args(argv)
    spec = load_spec(a.spec)
    t = varloc.load_file(a.varloc, spec['fn'])
    if t is None:
        sys.exit(f'zmap.famconf: no table for {spec["fn"]}')
    text, rep = build(spec, t)
    out = os.path.join(os.path.dirname(os.path.abspath(a.spec)), 'Gen.lean')
    if a.check:
        with open(out) as fh:
            if fh.read() != text:
                sys.exit(f'zmap.famconf: {out} is stale')
    else:
        with open(out, 'w') as fh:
            fh.write(text)
    print(json.dumps({k: v for k, v in rep.items() if k != 'cuts'}))
    for name, c in rep['cuts'].items():
        print(f'  {name:6} {c["pc"]:#x}: table {c["generated"]} (kept {c["kept"]}, rejected '
              f'{c["dropped"]}, spec terms {c["phase"]}), hand {c["hand"]}, '
              f'unmapped {c["unmapped"]}')


if __name__ == '__main__':
    main()
