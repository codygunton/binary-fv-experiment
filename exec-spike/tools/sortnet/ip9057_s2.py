"""S33 segment 2 of the in-place branch of `__anon_9057`: block tagging and sorting (block.zig 608-632).

Cuts (in `REACH`, `ip9057.py`): 0x80070b0c, 0x80070b38, 0x80070b98, 0x80070ce8, 0x80070d90, 0x80070dc8, 0x80070e50, 0x80070ebc, 0x80070f10, 0x80070f18, 0x80070f48, 0x80070f68, 0x80070f84, 0x80070fe4.

`FORMS`: pc -> (cut definition, start state of the run, cut fact), as in `ip9057.py`; a cut
listed here gets its run (`Ip1Runs.lean`), its table entry and its cut lemma (`IpCuts.lean`).
`IMPORTS`: this segment's Lean form modules, imported by `IpTable.lean`.
Owned by one agent; `python3 tools/sortnet/ip9057.py` regenerates.
"""
CUTS = [0x80070b0c, 0x80070b38, 0x80070b98, 0x80070ce8, 0x80070d90, 0x80070dc8, 0x80070e50, 0x80070ebc, 0x80070f10, 0x80070f18, 0x80070f48, 0x80070f68, 0x80070f84, 0x80070fe4]
# `C9057/IpS2Forms.lean` (namespace `C9057.S2`: `S2.cs2`, phases `S2.S2`); the cut facts outside `SF` in `IpS2Cuts.lean` (`CUT_IMPORTS`).
# `SIx` (`IpS2Forms.lean`) is written out for `Ip1Runs.lean`, which does not import the forms.
_SIX = 'entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else if i = 27 then some (.bin .sub (.ptr 1 0) (%s)) else none) [frameR cfg, elemR] []'
FORMS = {
    0x80070b0c: ('S2.cs2 .b0c', 'SF cfg', 'S2.s2_cut'),
    0x80070b38: ('S2.cs2 .b38', 'SF cfg', 'S2.s2_cut'),
    0x80070b98: ('S2.cs2 .b98', 'SSw 21 11 11 11', 'S2.s2b98_cut'),
    0x80070ce8: ('S2.cs2 .ce8', 'SF cfg', 'S2.s2_cut'),
    0x80070d90: ('S2.cs2 .d90', 'SF cfg', 'S2.s2_cut'),
    0x80070dc8: ('S2.cs2 .dc8', 'SF cfg', 'S2.s2_cut'),
    0x80070e50: ('S2.cs2 .e50', _SIX % 'ix24 13', 'S2.s2e50_cut'),
    0x80070ebc: ('S2.cs2 .ebc', _SIX % '.bin .sub (.var 22) (.var 21)', 'S2.s2ebc_cut'),
    0x80070f10: ('S2.cs2 .f10', 'SF cfg', 'S2.s2_cut'),
    0x80070f18: ('S2.cs2 .f18', 'SF cfg', 'S2.s2_cut'),
    0x80070f48: ('S2.cs2 .f48', 'SF cfg', 'S2.s2_cut'),
    0x80070f68: ('S2.cs2 .f68', 'SF cfg', 'S2.s2_cut'),
    0x80070f84: ('S2.cs2 .f84', 'SF cfg', 'S2.s2_cut'),
}

# `B9057+0x578c` (the drop's `blockSwap` loop): four start states (`SD0` … `SD3`, `IpS2Forms.lean`),
# written out as `SIx` is; alt 0 in `FORMS`, alts 1–3 in `ALT_FORMS` (plan indices 392–394).
_SDH = "entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else if i = 1 then some (%s) "
_SD = {
    0: _SDH % '.ptr 1 0' + "else if i = 10 then some (.lit 0) else if i = 11 then some (.ptr 2 11) else if i = 21 then some (.ptr 3 0) else none) [frameR cfg, elemW, elemW, elemW] [⟨0, 384, 8, .ptr 1 0⟩]",
    1: _SDH % '.bin .sub (.ptr 1 0) (ix24 10)' + "else if i = 11 then some (.ptr 2 11) else if i = 21 then some (.ptr 3 0) else none) [frameR cfg, elemW, elemW, elemW, elemW] [⟨0, 384, 8, .ptr 4 0⟩]",
    2: _SDH % '.ptr 1 0' + "else if i = 10 then some (.lit 0) else if i = 11 then some (.ptr 1 11) else if i = 21 then some (.ptr 2 0) else none) [frameR cfg, elemW, elemW] [⟨0, 384, 8, .ptr 1 0⟩]",
    3: _SDH % '.bin .sub (.ptr 1 0) (ix24 10)' + "else if i = 11 then some (.ptr 1 11) else if i = 21 then some (.ptr 2 0) else none) [frameR cfg, elemW, elemW, elemW] [⟨0, 384, 8, .ptr 3 0⟩]",
}
FORMS[0x80070fe4] = ('S2.cs2 .d0', _SD[0], 'S2.s2d0_cut')
ALT_FORMS = {
    (0x80070fe4, 1): ('S2.cs2d1', _SD[1], 'S2.s2d1_cut'),
    (0x80070fe4, 2): ('S2.cs2d2', _SD[2], 'S2.s2d2_cut'),
    (0x80070fe4, 3): ('S2.cs2d3', _SD[3], 'S2.s2d3_cut'),
}
IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS2Forms']
CUT_IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS2Cuts']
