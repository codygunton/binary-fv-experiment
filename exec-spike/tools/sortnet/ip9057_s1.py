"""S33 segment 1 of the in-place branch of `__anon_9057`: the pair body and the pull-out rotation (block.zig 577-595, 704).

Cuts (in `REACH`, `ip9057.py`): 0x800701c4, 0x80070208, 0x80070340, 0x80070390, 0x80070420, 0x800705e0, 0x8007078c, 0x800708f8, 0x80070970.

`FORMS`: pc -> (cut definition, start state of the run, cut fact), as in `ip9057.py`; a cut
listed here gets its run (`Ip1Runs.lean`), its table entry and its cut lemma (`IpCuts.lean`).
`IMPORTS`: this segment's Lean form modules, imported by `IpTable.lean`; `CUT_IMPORTS`: its cut-fact
modules (after `Plan`), imported by `IpCuts.lean`.
Owned by one agent; `python3 tools/sortnet/ip9057.py` regenerates.
"""
CUTS = [0x800701c4, 0x80070208, 0x80070340, 0x80070390, 0x80070420, 0x800705e0, 0x8007078c, 0x800708f8, 0x80070970]
# `STg` (`C9057/IpS1Forms.lean`) written out for `Ip1Runs.lean`, which does not import the forms
_STG = ('entryState (fun i => if i = 27 then some (.bin .sub (.ptr 0 0) (.bin .sub (.bin .sll (.var 12) (.lit 5)) '
        '(.bin .sll (.var 12) (.lit 3)))) else if i = 11 then some (.ptr 1 11) else if i = 2 then some (.ptr 2 0) '
        'else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg] []')
FORMS = {
    # the end of segment 4's final merge (`C9057/IpW4Forms.lean`, S33 wave 2 W4; imported via `ip9057_s4.py`)
    0x800701c4: ('W4.c4w .cp', 'SF cfg', 'W4.w4_cut'),
    0x80070208: ('W4.c4w .dn', 'SF cfg', 'W4.w4_cut'),
    0x80070340: ('c7_70340', 'SF cfg', 'i6_cut'),
    0x80070390: ('c7_70390', 'SF cfg', 's1_cut'),
    0x80070420: ('c7_70420', 'SSw 12 12 10 11', 's1rA_cut'),
    0x800705e0: ('c7_705e0', 'SSw 11 12 12 11', 's1rB_cut'),
    0x8007078c: ('c7_7078c', 'SSw 18 12 10 11', 's1rC_cut'),
    0x800708f8: ('c7_708f8', 'SF cfg', 's1_cut'),
    0x80070970: ('c7_70970', _STG, 's1tg_cut'),
}
IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS1Forms']
CUT_IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS1Cuts', 'ZesuExec.Fn.SortBlock.C9057.IpS1TgCuts']
