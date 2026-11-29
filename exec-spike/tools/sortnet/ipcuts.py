"""Cut lemmas of B10553's in-place branch (plan indices 253-471), GO.md S28 sitting 10.

    python3 tools/sortnet/ipcuts.py [HITS_DIR] > ZesuExec/Fn/SortBlock/C10553/IpCutsGen.lean
    (cwd: package root; rerun after `make -C tools/zmap status` only before the module exists,
    since its own lemmas then show as closed)

Reads the cut lists `ip4_cuts` (Ip4List.lean), `ip1_cuts` (Ip1Lib.lean), `ip3_cuts` (Ip3FormsB.lean),
the cut definitions (Ip4Forms/Ip1Forms/Ip3Forms/Ip3FormsB) and `map/status.json` (open cut lemmas
only), and prints one theorem per open cut lemma whose family has a generic cut fact:

* P4: `ip4C` -> `ip4_cut`; `ci4X`/`ci4XI` -> `ip4_cutX` (assertion `False`);
* P1+P2: `i1C … (SF cfg)` -> `i1_cut`; `i1X` -> `i1x_cut`;
* P3: `ci_*` (`ihF`) -> `ih_cut`; `ci3 .ph` with start state `SF cfg` -> `i3_cut rfl rfl`;
  `cu3` -> `cu3_cut`.

The byte-loop cuts (`SBK`/`SB1` start states, `ip4CI`, `i1W`) and the other special states are left
out (their facts are stated per cut). With HITS_DIR (tier-1 candidates `<item>_<n>.lean` that
`prove_item.py` accepted, listed one per line in HITS_DIR/hits.txt as `<item> <file>`), a hit's
proof text is used instead of the generated one.
"""
import json
import os
import re
import sys

HEAD = '''import ZesuExec.Fn.SortBlock.C10553.IpCutLemmas

/-!
# `sort.block.block__anon_10553`: the in-place branch's cut lemmas, generated (S28 sitting 10)

Written by `tools/sortnet/ipcuts.py` (one line over the phase's generic cut fact; the tier-1
provers' accepted proofs where they hit). The hand-written first of each family and the special
states: `IpCutLemmas.lean`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc

set_option maxRecDepth 8000
'''
C = 'ZesuExec/Fn/SortBlock/C10553/'


def src(f):
    return open(C + f).read()


def cut_list(f, name):
    body = src(f).split(f'def {name} : List (Cut Machine × List Leaf) := [', 1)[1].split(']\n', 1)[0]
    out = []
    for chunk in body.split('_leaves)')[:-1]:
        cut = chunk[chunk.index('(') + 1:].rsplit(',', 1)[0]
        out.append(' '.join(cut.split()))
    return out


def i3_states():
    """`I3.S` per phase: True when the phase starts in `SF cfg`."""
    t = src('Ip3FormsB.lean')
    st = {}
    for m in re.finditer(r'^  \| \.(\w+) => \((SBK|SB1) cfg', t, re.M):
        st[m.group(1)] = False
    return st


def family(cut, defs):
    if cut.startswith('ci4X ') or cut.startswith('ci4XI '):
        return 'exact (ip4_cutX hA).elim'
    if cut.startswith('cu3 '):
        return 'exact (cu3_cut hA).elim'
    if cut.startswith('ci3 .'):
        return None if cut[5:] in defs['i3bk'] else 'exact i3_cut rfl rfl hA'
    if cut.startswith('ci_'):
        return 'exact ih_cut hA'
    d = defs['cuts'].get(cut)
    if d is None:
        return None
    if d.startswith('ip4C '):
        return 'exact ip4_cut hA'
    if d.startswith('i1X '):
        return 'exact i1x_cut hA'
    if d.startswith('i1C ') and '(SF cfg)' in d:
        return 'exact i1_cut hA'
    return None


def main():
    hits = {}
    if len(sys.argv) > 1:
        for ln in open(os.path.join(sys.argv[1], 'hits.txt')):
            if ln.strip():
                item, f = ln.split()
                hits[item] = open(f).read().strip()
    cuts_src = {}
    for f in ('Ip4Forms.lean', 'Ip1Forms.lean'):
        for m in re.finditer(r'^def (\w+) : Cut Machine := (.*)$', src(f), re.M):
            cuts_src[m.group(1)] = m.group(2)
    defs = {'cuts': cuts_src, 'i3bk': set(k for k, v in i3_states().items() if not v)}
    plan = cut_list('Ip4List.lean', 'ip4_cuts') + cut_list('Ip1Lib.lean', 'ip1_cuts') + \
        cut_list('Ip3FormsB.lean', 'ip3_cuts')
    assert len(plan) == 219, len(plan)
    st = json.load(open('map/status.json'))
    f = [x for x in st['functions'] if x['id'] == 'f_80076ed0'][0]
    print(HEAD)
    for k, cut in enumerate(plan):
        i = 253 + k
        c = f['cuts'][i]
        if c.get('cut_lemma') != 'open':
            continue
        alt = c.get('alt', 0)
        name = f'B10553.cut_{c["pc"]:08x}' + (f'_a{alt}' if alt else '')
        if name in hits:
            body = hits[name]
        else:
            tac = family(cut, defs)
            if tac is None:
                continue
            body = f'by\n  cut_intro; intro m mh hA; {tac}'
        print(f'theorem {name} : CutOK B10553.plan B10553.plan.cuts[{i}]! := {body}')
    print('\nend ZesuExec.Fn.SortBlock.C10553')


if __name__ == '__main__':
    main()
