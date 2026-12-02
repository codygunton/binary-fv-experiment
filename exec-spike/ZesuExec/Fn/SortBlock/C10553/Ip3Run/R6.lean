import ZesuExec.Fn.SortBlock.C10553.Ip3RunDefs

/-! Runs `runI3_b9b8` … `runI3_bcac` of `Ip3Runs.lean`, part 6 of 8; definitions in
`Ip3RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI3_b9b8 := run zesuImage netStops 400 addr% B10553 + 0x4ae8 (SF cfg)
sym_run runI3_b9fc := run zesuImage netStops 400 addr% B10553 + 0x4b2c (SF cfg)
sym_run runI3_ba10 := run zesuImage netStops 400 addr% B10553 + 0x4b40 (SBK cfg 16 (some 15) 17 none)
sym_run runI3_ba3c := run zesuImage netStops 400 addr% B10553 + 0x4b6c (SF cfg)
sym_run runI3_ba54 := run zesuImage netStops 400 addr% B10553 + 0x4b84 (SF cfg)
sym_run runI3_ba6c := run zesuImage netStops 400 addr% B10553 + 0x4b9c (SBK cfg 16 (some 15) 17 (some 15))
sym_run runI3_baa0 := run zesuImage netStops 400 addr% B10553 + 0x4bd0 (SF cfg)
sym_run runI3_bab4 := run zesuImage netStops 400 addr% B10553 + 0x4be4 (SBK cfg 15 (some 14) 16 none)
sym_run runI3_baf4 := run zesuImage netStops 400 addr% B10553 + 0x4c24 (SF cfg)
sym_run runI3_bb08 := run zesuImage netStops 400 addr% B10553 + 0x4c38 (SBK cfg 13 (some 12) 14 none)
sym_run runI3_bb50 := run zesuImage netStops 400 addr% B10553 + 0x4c80 (SF cfg)
sym_run runI3_bb60 := run zesuImage netStops 400 addr% B10553 + 0x4c90 (SBK cfg 14 (some 13) 15 none)
sym_run runI3_bbe8 := run zesuImage netStops 400 addr% B10553 + 0x4d18 (SF cfg)
sym_run runI3_bc64 := run zesuImage netStops 400 addr% B10553 + 0x4d94 (SF cfg)
sym_run runI3_bc84 := run zesuImage netStops 400 addr% B10553 + 0x4db4 (SF cfg)
sym_run runI3_bcac := run zesuImage netStops 400 addr% B10553 + 0x4ddc (SBK cfg 12 none 11 none)

end ZesuExec.Fn.SortBlock.C10553
