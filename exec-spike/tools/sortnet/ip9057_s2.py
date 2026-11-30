"""S33 segment 2 of the in-place branch of `__anon_9057`: block tagging and sorting (block.zig 608-632).

Cuts (in `REACH`, `ip9057.py`): 0x80070b0c, 0x80070b38, 0x80070b98, 0x80070ce8, 0x80070d90, 0x80070dc8, 0x80070e50, 0x80070ebc, 0x80070f10, 0x80070f18, 0x80070f48, 0x80070f68, 0x80070f84, 0x80070fe4.

`FORMS`: pc -> (cut definition, start state of the run, cut fact), as in `ip9057.py`; a cut
listed here gets its run (`Ip1Runs.lean`), its table entry and its cut lemma (`IpCuts.lean`).
`IMPORTS`: this segment's Lean form modules, imported by `IpTable.lean`.
Owned by one agent; `python3 tools/sortnet/ip9057.py` regenerates.
"""
CUTS = [0x80070b0c, 0x80070b38, 0x80070b98, 0x80070ce8, 0x80070d90, 0x80070dc8, 0x80070e50, 0x80070ebc, 0x80070f10, 0x80070f18, 0x80070f48, 0x80070f68, 0x80070f84, 0x80070fe4]
# `C9057/IpS2Forms.lean` (`cs2`, `S2`); the cut facts outside `SF` in `IpS2Cuts.lean` (`CUT_IMPORTS`).
# `SIx` (`IpS2Forms.lean`) is written out for `Ip1Runs.lean`, which does not import the forms.
_SIX = 'entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else if i = 27 then some (.bin .sub (.ptr 1 0) (%s)) else none) [frameR cfg, elemR] []'
FORMS = {
    0x80070b0c: ('cs2 .b0c', 'SF cfg', 's2_cut'),
    0x80070b38: ('cs2 .b38', 'SF cfg', 's2_cut'),
    0x80070b98: ('cs2 .b98', 'SSw 21 11 11 11', 's2b98_cut'),
    0x80070ce8: ('cs2 .ce8', 'SF cfg', 's2_cut'),
    0x80070d90: ('cs2 .d90', 'SF cfg', 's2_cut'),
    0x80070dc8: ('cs2 .dc8', 'SF cfg', 's2_cut'),
    0x80070e50: ('cs2 .e50', _SIX % 'ix24 13', 's2e50_cut'),
    0x80070ebc: ('cs2 .ebc', _SIX % '.bin .sub (.var 22) (.var 21)', 's2ebc_cut'),
    0x80070f10: ('cs2 .f10', 'SF cfg', 's2_cut'),
    0x80070f18: ('cs2 .f18', 'SF cfg', 's2_cut'),
    0x80070f48: ('cs2 .f48', 'SF cfg', 's2_cut'),
    0x80070f68: ('cs2 .f68', 'SF cfg', 's2_cut'),
    0x80070f84: ('cs2 .f84', 'SF cfg', 's2_cut'),
}
IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS2Forms']
CUT_IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS2Cuts']
