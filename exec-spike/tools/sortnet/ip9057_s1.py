"""S33 segment 1 of the in-place branch of `__anon_9057`: the pair body and the pull-out rotation (block.zig 577-595, 704).

Cuts (in `REACH`, `ip9057.py`): 0x800701c4, 0x80070208, 0x80070340, 0x80070390, 0x80070420, 0x800705e0, 0x8007078c, 0x800708f8, 0x80070970.

`FORMS`: pc -> (cut definition, start state of the run, cut fact), as in `ip9057.py`; a cut
listed here gets its run (`Ip1Runs.lean`), its table entry and its cut lemma (`IpCuts.lean`).
`IMPORTS`: this segment's Lean form modules, imported by `IpTable.lean`; `CUT_IMPORTS`: its cut-fact
modules (after `Plan`), imported by `IpCuts.lean`.
Owned by one agent; `python3 tools/sortnet/ip9057.py` regenerates.
"""
CUTS = [0x800701c4, 0x80070208, 0x80070340, 0x80070390, 0x80070420, 0x800705e0, 0x8007078c, 0x800708f8, 0x80070970]
FORMS = {
    0x80070340: ('c7_70340', 'SF cfg', 'i6_cut'),
    0x80070390: ('c7_70390', 'SF cfg', 's1_cut'),
    0x80070420: ('c7_70420', 'SSw 12 12 10 11', 's1rA_cut'),
    0x800705e0: ('c7_705e0', 'SSw 11 12 12 11', 's1rB_cut'),
    0x8007078c: ('c7_7078c', 'SSw 18 12 10 11', 's1rC_cut'),
    0x800708f8: ('c7_708f8', 'SF cfg', 's1_cut'),
}
IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS1Forms']
CUT_IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS1Cuts']
