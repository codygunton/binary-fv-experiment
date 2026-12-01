"""S33 segment 5 of the in-place branch of `__anon_9057`: the redistribution of the buffers (block.zig 722-733).

Cuts (in `REACH`, `ip9057.py`): 0x8007305c, 0x80073064, 0x80073074, 0x8007317c, 0x80073188, 0x800731a8, 0x800731e4, 0x80073238, 0x800732a8, 0x800732c8, 0x800732ec, 0x8007331c, 0x80073350, 0x80073380, 0x800733a8, 0x80073444, 0x80073590, 0x80073638, 0x80073784, 0x800737e8.

`FORMS`: pc -> (cut definition, start state of the run, cut fact), as in `ip9057.py`; a cut
listed here gets its run (`Ip1Runs.lean`), its table entry and its cut lemma (`IpCuts.lean`).
`IMPORTS`: this segment's Lean form modules, imported by `IpTable.lean`.
Owned by one agent; `python3 tools/sortnet/ip9057.py` regenerates.
"""
CUTS = [0x8007305c, 0x80073064, 0x80073074, 0x8007317c, 0x80073188, 0x800731a8, 0x800731e4, 0x80073238, 0x800732a8, 0x800732c8, 0x800732ec, 0x8007331c, 0x80073350, 0x80073380, 0x800733a8, 0x80073444, 0x80073590, 0x80073638, 0x80073784, 0x800737e8]
# start states written out where no module `Ip1Runs.lean` imports defines them: `SIs` and `SRl`
# (`C9057/IpS5Forms.lean`, the same terms)
SIS = 'entryState (fun i => if i = 19 then some (.ptr 0 0) else if i = 2 then some (.ptr 1 0) else if i = 8 then some (.ptr 1 cfg.fs) else none) [⟨some 48, 1, true⟩, frameR cfg] []'
SRL = 'entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else if i = 12 then some (.ptr 0 12680) else if i = 27 then some (.bin .sub (.ptr 1 0) (ix24 13)) else none) [frameR cfg, elemR] []'
FORMS = {
    0x8007305c: ('c7305c', 'SF cfg', 's5_cut'), 0x80073064: ('c73064', 'SF cfg', 's5_cut'),
    0x80073074: ('c73074', SIS, 's5i_cut'), 0x8007317c: ('c7317c', 'SF cfg', 's5_cut'),
    0x80073188: ('c73188', 'SF cfg', 's5_cut'), 0x800731a8: ('c731a8', 'SPl', 's5l_cut'),
    0x800731e4: ('c731e4', 'SF cfg', 's5_cut'), 0x80073238: ('c73238', SRL, 's5r_cut'),
    0x800732a8: ('c732a8', 'SF cfg', 's5_cut'), 0x800732c8: ('c732c8', 'SF cfg', 's5_cut'),
    0x800732ec: ('c732ec', 'SF cfg', 's5_cut'), 0x8007331c: ('c7331c', 'SF cfg', 's5_cut'),
    0x80073350: ('c73350', 'SF cfg', 's5_cut'), 0x80073380: ('c73380', 'SF cfg', 's5_cut'),
    0x800733a8: ('c733a8', 'SF cfg', 's5_cut'), 0x80073444: ('c73444', 'SSw 13 12 12 11', 's5w1_cut'),
    0x80073590: ('c73590', 'SF cfg', 's5_cut'), 0x80073638: ('c73638', 'SSw 11 12 10 11', 's5w2_cut'),
    0x80073784: ('c73784', 'SF cfg', 's5_cut'), 0x800737e8: ('c737e8', 'SSw 11 12 10 11', 's5w3_cut'),
}
IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS5Forms']
CUT_IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS5Cuts']
