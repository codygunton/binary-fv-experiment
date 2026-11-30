"""S33 segment 4 of the in-place branch of `__anon_9057`: the last rotation and the tail merge (block.zig 678-706).

Cuts (in `REACH`, `ip9057.py`): 0x8007242c, 0x80072620, 0x80072780, 0x800727d0, 0x80072930, 0x800729d8, 0x80072be8, 0x80072c24, 0x80072c6c, 0x80072c80, 0x80072d84, 0x80072dc8, 0x80072ddc, 0x80072df4, 0x80072e1c, 0x80072e3c, 0x80072ebc.

`FORMS`: pc -> (cut definition, start state of the run, cut fact), as in `ip9057.py`; a cut
listed here gets its run (`Ip1Runs.lean`), its table entry and its cut lemma (`IpCuts.lean`).
`IMPORTS`: this segment's Lean form modules, imported by `IpTable.lean`; `CUT_IMPORTS` the cut-fact
module of its element-loop cuts (imported by `IpCuts.lean` only).
Owned by one agent; `python3 tools/sortnet/ip9057.py` regenerates.
"""
CUTS = [0x8007242c, 0x80072620, 0x80072780, 0x800727d0, 0x80072930, 0x800729d8, 0x80072be8, 0x80072c24, 0x80072c6c, 0x80072c80, 0x80072d84, 0x80072dc8, 0x80072ddc, 0x80072df4, 0x80072e1c, 0x80072e3c, 0x80072ebc]

# phase of `C9057/IpS4Forms.lean` (namespace `C9057.S4`, phases `S4.S4`) per cut, in `CUTS` order
PH = ['r1', 'r2', 'rj', 'r3', 'rd', 'bw', 'f0', 'e0', 'e1', 'e2', 'i0', 'i1', 'i2', 'i3', 'i4', 'i5', 'i6']

# `SIx r0 s0 r1 s1` (`IpS4Lib.lean`) spelled out: `Ip1Runs.lean` cannot import this segment's modules
NX = '(.bin .xor (.var 14) (.lit 18446744073709551615))'
IX24N = '(.bin .sub (.bin .sll %s (.lit 5)) (.bin .sll %s (.lit 3)))' % (NX, NX)


def six(r0, s0, r1, s1):
    return ('entryState (fun i => if i = %d then some %s else if i = %d then some %s '
            'else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) '
            '[elemW, elemW, frameR cfg] []' % (r0, s0, r1, s1))


STATE = {
    'r1': six(11, '(.bin .sub (.ptr 0 0) (ix24 14))', 10, '(.bin .sub (.ptr 1 0) %s)' % IX24N),
    'r2': six(10, '(.bin .sub (.ptr 0 0) (ix24 16))', 17, '(.ptr 1 12)'),
    'r3': six(10, '(.bin .sub (.ptr 0 0) (ix24 15))', 12, '(.ptr 1 12)'),
    'bw': six(1, '(.bin .sub (.ptr 0 0) (ix24 11))', 10, '(.bin .sub (.ptr 1 0) (ix24 11))'),
    'e2': 'SEl 21 20 9',
    'i6': six(11, '(.ptr 0 11)', 12, '(.ptr 1 11)'),
}
# cut facts: `s4_cut` for `SF` phases, `IpS4Cuts.lean` for the others
FACT = {p: 'S4.s4%s_cut' % p for p in STATE}

FORMS = {pc: ('S4.c4 .%s' % p, STATE.get(p, 'SF cfg'), FACT.get(p, 'S4.s4_cut rfl (fun _ _ => rfl)'))
         for pc, p in zip(CUTS, PH)}
IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS4Forms', 'ZesuExec.Fn.SortBlock.C9057.IpW4Forms']
CUT_IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS4Cuts']
