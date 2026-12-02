#!/usr/bin/env python3
"""The in-place branch of `sort.block.block__anon_9057` (`0x8006b858`): its cuts in the plan.

    python3 tools/sortnet/ip9057.py            (from exec-spike/)

Writes `ZesuExec/Fn/SortBlock/C9057/IpRuns.lean` (one `sym_run` per cut), `IpTable.lean`
(`ipTable`, plan indices from 235) and `IpCuts.lean` (the cut lemmas of the unreachable cuts).

The in-place cuts are every map cut of the copy outside the short arms, the network loop
(`C9057/NetTable.lean`) and the merge levels (`C9057/LvTable.lean`): P1 (`math.sqrt`, the buffer
search, `0x8006dd3c` … `0x8006e300`, `0x8006e428`) and `0x8006edbc` … `0x800740ac` (157). Each is
matched to its `__anon_10553` counterpart by block.zig line and inline chain (`/tmp/s28c2/*.chain`);
`DUP` are those whose counterpart is reachable only with duplicate keys (10553 assertion `False`),
with the counterpart and the start state of the run (`SX`, `C9057/IpLib.lean`; `SF cfg` when the
frame alone suffices). The table order is fixed: `DUP` in address order (indices 235–287), then
the reachable cuts in `REACH` order (indices 288–391): address order, except that the pair loop's
cuts `0x80070258`, `0x80070214`, `0x8007030c` come before `0x800701c4`, `0x80070208` (their forms
came first). A `REACH` cut without a form is a placeholder (`ipX`, no leaves, no item; S33), so
forms may be added in any order. The forms of the last 75 `REACH` cuts are in five segment
modules `ip9057_s1.py` … `ip9057_s5.py` (S33), one owner each.
"""
import importlib
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

C = 'ZesuExec/Fn/SortBlock/C9057/'
BASE = 235
ZL = '[' + ', '.join('(%d, 0)' % i for i in range(1, 32) if i not in (2, 8, 16)) + ']'

# pc: (10553 counterpart(s), start state)
DUP = {
    # P1: the B-side search, the next range, binaryLast over [index, end), the largest-buffer arm
    0x8006de10: ('0x80079c54', 'SF cfg'), 0x8006de1c: ('0x80079c48', 'SF cfg'),
    0x8006df3c: ('0x80079d4c', 'SF cfg'), 0x8006df6c: ('0x80079d6c', 'SF cfg'),
    0x8006e140: ('0x80079f2c', 'SF cfg'), 0x8006e15c: ('0x80079f48', 'SF cfg'),
    0x8006e178: ('0x80079f88', 'SX [] [] [248]'),
    0x8006e1cc: ('0x80079fc0', 'SF cfg'), 0x8006e1fc: ('0x80079fe8', 'SF cfg'),
    0x8006e21c: ('0x80079ffc', 'SF cfg'), 0x8006e24c: ('0x8007a01c', 'SF cfg'),
    0x8006e27c: ('0x8007a040', 'SF cfg'), 0x8006e2ac: ('0x8007a060', 'SF cfg'),
    0x8006e2e0: ('0x8007a120', 'SF cfg'), 0x8006e300: ('0x8007a15c', 'SX [23] [] []'),
    0x8006e428: ('0x8007a250', 'SF cfg'),
    # P2: binaryFirst over [start, index), the first reversal, the right pull
    0x8006ef7c: ('0x8007a764', 'SF cfg'), 0x8006efac: ('0x8007a784', 'SF cfg'),
    0x8006f128: ('0x8007a828/0x8007a83c', 'SX [16] %s []' % ZL),
    0x8006f874: ('0x8007a97c', 'SX [] [] [192]'),
    0x8006f92c: ('0x8007a9a4', 'SX [12, 27] [(22, 0)] []'),
    0x8006f974: ('0x8007aa00', 'SF cfg'), 0x8006f994: ('0x8007aa24', 'SF cfg'),
    0x8006f9b0: ('0x8007aa5c', 'SF cfg'), 0x8006f9e0: ('0x8007aa7c', 'SF cfg'),
    0x8006fa04: ('0x8007aaa4', 'SF cfg'), 0x8006fa34: ('0x8007aac4', 'SF cfg'),
    0x8006fa5c: ('0x8007aae4', 'SF cfg'),
    0x8006fb08: ('0x8007ab24/0x8007ab38', 'SX [15, 14] [] [] [376]'),
    0x8006fc74: ('0x8007ab64', 'SF cfg'),
    0x8006fd7c: ('0x8007aba4/0x8007abb8', 'SX [22] [(17, 0), (16, 0)] []'),
    0x8006fedc: ('0x8007abe4', 'SF cfg'),
    0x8006ff5c: ('0x8007ac04/0x8007ac18', 'SX [11, 10] [] []'),
    # buffer2 pulled from a B range
    0x800740ac: ('0x8007cbe4', 'SF cfg'),
    # P3: mergeInPlace (called here; 10553 inlined it), the rotation at block.zig 665
    0x80071444: ('0x8007b678…0x8007b88c', 'SF cfg'),
    0x80071594: ('0x8007b9fc/0x8007ba10', 'SX [1, 15] [(14, 0)] []'),
    0x80071704: ('0x8007ba3c', 'SF cfg'),
    0x80071748: ('0x8007ba54/0x8007ba6c', 'SX [1, 12] [(13, 0)] []'),
    0x800718f0: ('0x8007baa0/0x8007bab4', 'SX [12, 10] [(13, 0)] []'),
    0x80072d14: ('0x8007b114…0x8007b1fc', 'SF cfg'),
    # P4: the right redistribution (pull[1] is empty)
    0x80073950: ('0x8007c97c', 'SF cfg'),
    0x800739a0: ('0x8007c9a8', 'SX [12] [(21, 0)] [256]'),
    0x80073a00: ('0x8007c9f0', 'SF cfg'), 0x80073a30: ('0x8007ca18', 'SF cfg'),
    0x80073a44: ('0x8007ca2c', 'SF cfg'), 0x80073a74: ('0x8007ca4c', 'SF cfg'),
    0x80073a98: ('0x8007ca70', 'SF cfg'), 0x80073ac8: ('0x8007ca90', 'SF cfg'),
    0x80073bb8: ('0x8007cae0/0x8007caf4', 'SX [16, 15] [] []'),
    0x80073d04: ('0x8007cb20', 'SF cfg'),
    0x80073d88: ('0x8007cb38/0x8007cb4c', 'SX [13, 14] [] []'),
    0x80073ed4: ('0x8007cb78', 'SF cfg'),
    0x80073f38: ('0x8007cb88/0x8007cb9c', 'SX [23, 11] [] []'),
}

REACH = [
    0x8006dd3c, 0x8006dd50, 0x8006ddb0, 0x8006de50, 0x8006de98, 0x8006deec, 0x8006df18, 0x8006dfa0,
    0x8006dfd0, 0x8006e008, 0x8006e014,
    0x8006edbc, 0x8006edd0, 0x8006ede8, 0x8006ee0c, 0x8006ee2c, 0x8006ee84, 0x8006eef8, 0x8006ef48,
    0x8006ef6c, 0x8006efd4, 0x8006f004, 0x8006f498, 0x8006f524, 0x8006f670, 0x8006f6d8, 0x80070258,
    0x80070214, 0x8007030c, 0x800701c4, 0x80070208, 0x80070340, 0x80070390, 0x80070420,
    0x800705e0, 0x8007078c, 0x800708f8, 0x80070970, 0x80070b0c, 0x80070b38, 0x80070b98, 0x80070ce8,
    0x80070d90, 0x80070dc8, 0x80070e50, 0x80070ebc, 0x80070f10, 0x80070f18, 0x80070f48, 0x80070f68,
    0x80070f84, 0x80070fe4, 0x800712e0, 0x80071328, 0x8007133c, 0x800713b4, 0x800713dc, 0x80071484,
    0x800714c8, 0x800714d4, 0x8007151c, 0x80071a74, 0x80071c48, 0x80071e2c, 0x80071e84, 0x80071ea0,
    0x80072264, 0x8007242c, 0x80072620, 0x80072780, 0x800727d0, 0x80072930, 0x800729d8, 0x80072be8,
    0x80072c24, 0x80072c6c, 0x80072c80, 0x80072d84, 0x80072dc8, 0x80072ddc, 0x80072df4, 0x80072e1c,
    0x80072e3c, 0x80072ebc, 0x8007305c, 0x80073064, 0x80073074, 0x8007317c, 0x80073188, 0x800731a8,
    0x800731e4, 0x80073238, 0x800732a8, 0x800732c8, 0x800732ec, 0x8007331c, 0x80073350, 0x80073380,
    0x800733a8, 0x80073444, 0x80073590, 0x80073638, 0x80073784, 0x800737e8,
]

# leaves of each DUP cut's run (the `sym_run` logs of `IpRuns.lean`; 111 in all)
NLEAVES = dict(zip(sorted(DUP), [
    1, 2, 1, 4, 1, 2, 2, 2, 3, 1, 4, 1, 4, 1, 9, 1, 1, 3, 2, 2, 2, 1, 4, 1, 2, 1, 2, 2, 2, 2, 2, 2,
    2, 1, 2, 1, 3, 2, 1, 2, 3, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 2, 1]))

HEAD = '''/-!
# `sort.block.block__anon_9057`: {what} (programme plan S28)

Generated by `tools/sortnet/ip9057.py`; regenerate rather than edit.{more}
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym{vc}
'''
END = '\nend ZesuExec.Fn.SortBlock.C9057\n'

# reachable cuts with a form (`C9057/Ip1Forms.lean`, `Ip2Forms.lean`, `IpP2Forms.lean`, `IpPlForms.lean`,
# `IpRotForms.lean`, `IpP3Forms.lean`; the `SSw` cut facts in `IpRotCuts.lean`), added in
# `REACH` order: (cut, start state of the run, cut fact); a cut fact `None` is an `ipX` cut (reached
# only through `DUP` cuts) with the number of leaves of its run, all vacuous like `DUP`'s
FORMS = {
    0x8006dd3c: ('c1dd3c', 'SF cfg', 'i1_cut'), 0x8006dd50: ('c1dd50', 'SF cfg', 'i1_cut'),
    0x8006ddb0: ('c1ddb0', 'SF cfg', 'i1_cut'), 0x8006de50: ('c1de50', 'SF cfg', 'i1_cut'),
    0x8006de98: ('c1de98', 'SEi', 'i1e_cut'),
    0x8006deec: ('c2deec', 'SF cfg', 'i2_cut'), 0x8006df18: ('c2df18', 'SF cfg', 'i2_cut'),
    0x8006dfa0: ('c2dfa0', 'SF cfg', 'i2_cut'), 0x8006dfd0: ('c2dfd0', 'SF cfg', 'i2_cut'),
    0x8006e008: ('c2e008', 'SF cfg', 'i2_cut'), 0x8006e014: ('c2e014', 'SX [] [] [] [376]', 'i2z_cut'),
    0x8006edbc: ('ipX (addr% B9057 + 0x3564) (SF cfg)', 'SF cfg', None, 1),
    0x8006edd0: ('c3edd0', 'SF cfg', 'i3_cut'), 0x8006ede8: ('c3ede8', 'SF cfg', 'i3_cut'),
    0x8006ee0c: ('c3ee0c', 'SF cfg', 'i3_cut'), 0x8006ee2c: ('c3ee2c', 'SPl', 'i3p_cut'),
    0x8006ee84: ('c4ee84', 'SPd', 'i4d_cut'), 0x8006eef8: ('c4eef8', 'SEj', 'i4e_cut'),
    0x8006ef48: ('c4ef48', 'SF cfg', 'i4_cut'), 0x8006ef6c: ('c4ef6c', 'SF cfg', 'i4_cut'),
    0x8006efd4: ('c4efd4', 'SF cfg', 'i4_cut'), 0x8006f004: ('c4f004', 'SF cfg', 'i4_cut'),
    0x8006f498: ('c5f498', 'SF cfg', 'i5_cut'), 0x8006f524: ('c5f524', 'SSw 15 11 16 23', 'i5o_cut'),
    0x8006f670: ('c5f670', 'SF cfg', 'i5_cut'), 0x8006f6d8: ('c5f6d8', 'SSw 11 11 10 23', 'i5t_cut'),
    0x80070258: ('c6_70258', 'SF cfg', 'i6_cut'), 0x80070214: ('c6_70214', 'SF cfg', 'i6_cut'),
    0x8007030c: ('c6_7030c', 'SF cfg', 'i6_cut'),
}

# the S33 segments of the rest of `REACH` (`tools/sortnet/ip9057_s<k>.py`, one owner each): their
# `FORMS` entries and the form modules `IpTable.lean` imports. A `REACH` cut with no form yet
# keeps its index as a placeholder: `ipX` (assertion `False`) with no leaves and no item, so that
# the leaves into it stay open and no index moves when its form arrives.
SEGS = ['ip9057_s%d' % k for k in range(1, 6)]
SEG_IMPORTS = []
ALT_FORMS = {}
CUT_IMPORTS = []  # modules with cut facts that need the plan (imported by `IpCuts.lean` only)
for _s in SEGS:
    _m = importlib.import_module(_s)
    assert not set(_m.FORMS) & set(FORMS), _s
    FORMS.update(_m.FORMS)
    SEG_IMPORTS += _m.IMPORTS
    CUT_IMPORTS += getattr(_m, 'CUT_IMPORTS', [])
    ALT_FORMS.update(getattr(_m, 'ALT_FORMS', {}))

# alt cuts (a second cut at a `REACH` pc, `alt := k` in its `Cut`), after `REACH` in this fixed
# order (indices from 392; append only, the coordinator assigns): (pc, alt). Their forms are a
# segment's `ALT_FORMS` (pc, alt) -> (cut definition, start state, cut fact); one not yet given is
# a placeholder `ipX` with `alt` set.
ALTS = [(0x80070fe4, 1), (0x80070fe4, 2), (0x80070fe4, 3)]

ENTRY = 0x8006b858


def rel(pc):
    """`pc` as `addr%` text (S31)."""
    return 'addr%% B9057 + 0x%x' % (pc - ENTRY)


def off(pc):
    """The item name's offset (S31: `B9057.cut_<off>`)."""
    return '%x' % (pc - ENTRY)


def name(pc):
    return 'runIp%05x' % (pc & 0xfffff)


def main():
    dup = sorted(DUP)
    assert len(dup) == 53 and len(REACH) == 104 and not set(dup) & set(REACH)
    assert len(set(REACH)) == 104
    runs = ['import ZesuExec.Fn.SortBlock.C9057.IpLib', '',
            HEAD.format(what='runs of the in-place branch\'s unreachable cuts', vc='', more='''
One run per cut of `DUP` (the cuts reachable only with duplicate keys), from the start state
`SF cfg` or `SX …` (`IpLib.lean`).''')]
    for pc in dup:
        runs.append('-- %s' % DUP[pc][0])
        runs.append('sym_run %s := run zesuImage cutPcs 400 0x%08x (%s)' % (name(pc), pc, DUP[pc][1]))
    runs.append(END)
    formed = [pc for pc in REACH if pc in FORMS]
    runs1 = ['import ZesuExec.Fn.SortBlock.C9057.IpLib', 'import ZesuExec.Fn.SortBlock.C9057.IpStates',
             'import ZesuExec.Fn.SortBlock.C9057.Addr', '',
             HEAD.format(what='runs of the in-place branch\'s reachable cuts', vc='', more='''
One run per reachable cut whose form exists (`FORMS`; `C9057/Ip1Forms.lean`, `Ip2Forms.lean`,
`IpP2Forms.lean`, `IpPlForms.lean`, `IpRotForms.lean`), from `SF cfg`, a state of `IpStates.lean`,
`SSw` (`LvElem.lean`) or `SX` (`IpLib.lean`).''')]
    for pc in formed:
        runs1.append('sym_run %s := run zesuImage cutPcs 400 %s (%s)' % (name(pc), rel(pc), FORMS[pc][1]))
    for pc, a in ALTS:
        if (pc, a) in ALT_FORMS:
            runs1.append('sym_run %s_a%d := run zesuImage cutPcs 400 %s (%s)' %
                         (name(pc), a, rel(pc), ALT_FORMS[(pc, a)][1]))
    runs1.append(END)
    tab = ['import ZesuExec.Fn.SortBlock.C9057.IpP3Forms'] + ['import %s' % m for m in SEG_IMPORTS] + ['',
           HEAD.format(what='the in-place merge level\'s cuts in the plan', vc=' ZesuExec.Vc', more='''
`ipTable` is the in-place branch's cuts (block.zig 319–751) and their leaves, appended to the
plan after the merge levels' (`C9057/Plan.lean`; first index 235). The order is fixed: the 53
cuts reachable only with duplicate keys (assertion `False`, `ipX`) in address order (indices
235–287), then the 104 reachable ones in `REACH` order (indices 288–391); %d have their form,
the other %d are placeholders (`ipX` with no leaves) until theirs is added.''' % (len(formed), 104 - len(formed)))]
    tab.append('def ipTable : List (Cut Machine × List Leaf) := [')
    rows = ['  (ipX (%s) (%s), %s_leaves)' % (rel(pc), DUP[pc][1], name(pc)) for pc in dup]
    rows += ['  (%s, %s_leaves)' % (FORMS[pc][0], name(pc)) if pc in FORMS
             else '  (ipX (%s) (SF cfg), [])' % rel(pc) for pc in REACH]
    rows += ['  (%s, %s_a%d_leaves)' % (ALT_FORMS[(pc, a)][0], name(pc), a) if (pc, a) in ALT_FORMS
             else '  ({ ipX (%s) (SF cfg) with alt := %d }, [])' % (rel(pc), a) for pc, a in ALTS]
    tab.append(',\n'.join(rows) + ']')
    tab.append('\ntheorem ipTable_length : ipTable.length = %d := rfl' % (53 + len(REACH) + len(ALTS)))
    tab.append(END)
    cuts = ['import ZesuExec.Fn.SortBlock.C9057.Plan', 'import ZesuExec.Fn.SortBlock.C9057.IpRotCuts',
            'import ZesuExec.Vc.Tactics', 'import ZesuExec.Fn.SortBlock.C9057.Addr'] + \
           ['import %s' % m for m in CUT_IMPORTS] + ['',
            HEAD.format(what='the in-place branch\'s unreachable cuts: cut lemmas and leaves',
                        vc=' ZesuExec.Vc', more='''
Plan indices 235–287: assertion `False` (`ipX`), so each cut lemma and each leaf of the cut's run
is `False.elim` (%d leaves). Then the reachable cuts' cut lemmas (indices from 288), each from
its phase's cut fact (`i1_cut`, `i1e_cut`, `i2_cut`, `i2z_cut`, `i3_cut`, `i3p_cut`, `i4_cut`, `i4d_cut`,
`i4e_cut`, `i5_cut`, `i5o_cut`, `i5t_cut`, `i6_cut`) or, for a cut
reached only through those of 235–287 (assertion `False`), `False.elim` like them.''' % sum(NLEAVES.values())),
            'set_option maxRecDepth 8000', '']
    for k, pc in enumerate(dup):
        i = BASE + k
        cuts.append('theorem B9057.cut_%s : CutOK B9057.plan B9057.plan.cuts[%d]! := by\n'
                    '  intro g m h\n  exact False.elim h' % (off(pc), i))
        for j in range(NLEAVES[pc]):
            cuts.append('theorem B9057.leaf_%s_%d : LeafGoal B9057.plan B9057.plan.cuts[%d]! '
                        '(B9057.plan.leaves %s)[%d]! := by\n'
                        '  intro g m h\n  exact False.elim h' % (off(pc), j, i, rel(pc), j))
    for k, pc in enumerate(REACH):
        i = BASE + 53 + k
        if pc not in FORMS:
            continue
        if FORMS[pc][2] is None:
            cuts.append('theorem B9057.cut_%s : CutOK B9057.plan B9057.plan.cuts[%d]! := by\n'
                        '  intro g m h\n  exact False.elim h' % (off(pc), i))
            for j in range(FORMS[pc][3]):
                cuts.append('theorem B9057.leaf_%s_%d : LeafGoal B9057.plan B9057.plan.cuts[%d]! '
                            '(B9057.plan.leaves %s)[%d]! := by\n'
                            '  intro g m h\n  exact False.elim h' % (off(pc), j, i, rel(pc), j))
            continue
        cuts.append('theorem B9057.cut_%s : CutOK B9057.plan B9057.plan.cuts[%d]! := by\n'
                    '  cut_intro; intro m mh hA; exact %s hA' % (off(pc), i, FORMS[pc][2]))
    for k, (pc, a) in enumerate(ALTS):
        i = BASE + 53 + len(REACH) + k
        if (pc, a) in ALT_FORMS:
            cuts.append('theorem B9057.cut_%s_a%d : CutOK B9057.plan B9057.plan.cuts[%d]! := by\n'
                        '  cut_intro; intro m mh hA; exact %s hA' % (off(pc), a, i, ALT_FORMS[(pc, a)][2]))
    cuts.append(END)
    for f, t in (('IpRuns.lean', runs), ('Ip1Runs.lean', runs1), ('IpTable.lean', tab),
                 ('IpCuts.lean', cuts)):
        open(os.path.join(C, f), 'w').write('\n'.join(t))


if __name__ == '__main__':
    main()
