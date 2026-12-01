"""S33 segment 3 of the in-place branch of `__anon_9057`: merging the blocks (block.zig 644-662).

Cuts (in `REACH`, `ip9057.py`): 0x800712e0, 0x80071328, 0x8007133c, 0x800713b4, 0x800713dc, 0x80071484, 0x800714c8, 0x800714d4, 0x8007151c, 0x80071a74, 0x80071c48, 0x80071e2c, 0x80071e84, 0x80071ea0, 0x80072264.

`FORMS`: pc -> (cut definition, start state of the run, cut fact), as in `ip9057.py`; a cut
listed here gets its run (`Ip1Runs.lean`), its table entry and its cut lemma (`IpCuts.lean`).
`IMPORTS`: this segment's Lean form modules, imported by `IpTable.lean`; `CUT_IMPORTS` its cut-fact
modules (`IpCuts.lean` only).
The forms are `C9057/IpS3Forms.lean` (`S3.s3F`), the cut facts of the element-state cuts
`C9057/IpS3Cuts.lean`. `Ip1Runs.lean` cannot import the forms (they import it through
`Ip1Forms.lean`), so the runs of `b2`/`bb`/`ir2` spell out `S3.SBw`/`S3.SIr` (`SBW`, `SIR`).
Owned by one agent; `python3 tools/sortnet/ip9057.py` regenerates.
"""
CUTS = [0x800712e0, 0x80071328, 0x8007133c, 0x800713b4, 0x800713dc, 0x80071484, 0x800714c8, 0x800714d4, 0x8007151c, 0x80071a74, 0x80071c48, 0x80071e2c, 0x80071e84, 0x80071ea0, 0x80072264]


def SBW(rX, oX, rB, rI):
    """`S3.SBw rX oX rB rI`, unfolded."""
    return ('entryState (fun i => if i = %d then some (.ptr 0 ((%d : Nat) : Int)) '
            'else if i = %d then some (.bin .sub (.ptr 1 0) (ix24 %d)) '
            'else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) '
            '[elemW, elemW, frameR cfg] []' % (rX, oX, rB, rI))


SIR = ('entryState (fun i => if i = 22 then some (.ptr 0 0) else if i = 23 then some (.ptr 1 11) '
       'else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) '
       '[elemW, elemW, frameR cfg, elemW] [⟨2, 368, 8, .ptr 3 0⟩]')

SFC = 'S3.s3_cut rfl (fun _ _ => rfl)'
FORMS = {
    0x800712e0: ('S3.c712e0', 'SF cfg', SFC),
    0x80071328: ('S3.c71328', 'SF cfg', SFC),
    0x8007133c: ('S3.c7133c', 'SEl 22 21 9', 'S3.s3ir_cut'),
    0x800713b4: ('S3.c713b4', 'SF cfg', SFC),
    0x800713dc: ('S3.c713dc', 'SF cfg', SFC),
    0x80071484: ('S3.c71484', 'SF cfg', SFC),
    0x800714c8: ('S3.c714c8', 'SF cfg', SFC),
    0x800714d4: ('S3.c714d4', 'SF cfg', SFC),
    0x8007151c: ('S3.c7151c', 'SF cfg', SFC),
    0x80071a74: ('S3.c71a74', SBW(11, 11, 1, 10), 'S3.s3b2_cut'),
    0x80071c48: ('S3.c71c48', SBW(12, 11, 11, 10), 'S3.s3bb_cut'),
    0x80071e2c: ('S3.c71e2c', 'SF cfg', SFC),
    0x80071e84: ('S3.c71e84', 'SF cfg', SFC),
    0x80071ea0: ('S3.c71ea0', SIR, 'S3.s3ir2_cut'),
    0x80072264: ('S3.c72264', 'SSw 12 11 11 11', 'S3.s3bs2_cut'),
}
IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS3Forms']
CUT_IMPORTS = ['ZesuExec.Fn.SortBlock.C9057.IpS3Cuts']
