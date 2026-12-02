import ZesuExec.Fn.SortBlock.C10553.Ip3RunDefs

/-! Runs `runI3_bd28` … `runI3_c120` of `Ip3Runs.lean`, part 7 of 8; definitions in
`Ip3RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI3_bd28 := run zesuImage netStops 400 addr% B10553 + 0x4e58 (SBK cfg 10 none 26 none)
sym_run runI3_be50 := run zesuImage netStops 400 addr% B10553 + 0x4f80 (SF cfg)
sym_run runI3_be64 := run zesuImage netStops 400 addr% B10553 + 0x4f94 (SBK cfg 17 none 16 none)
sym_run runI3_bef8 := run zesuImage netStops 400 addr% B10553 + 0x5028 (SF cfg)
sym_run runI3_bf10 := run zesuImage netStops 400 addr% B10553 + 0x5040 (SBK cfg 16 (some 15) 17 (some 15))
sym_run runI3_bf54 := run zesuImage netStops 400 addr% B10553 + 0x5084 (SF cfg)
sym_run runI3_bf64 := run zesuImage netStops 400 addr% B10553 + 0x5094 (SBK cfg 5 (some 17) 6 none)
sym_run runI3_bf90 := run zesuImage netStops 400 addr% B10553 + 0x50c0 (SF cfg)
sym_run runI3_bfa0 := run zesuImage netStops 400 addr% B10553 + 0x50d0 (SF cfg)
sym_run runI3_bfb0 := run zesuImage netStops 400 addr% B10553 + 0x50e0 (SBK cfg 16 (some 15) 17 none)
sym_run runI3_bfdc := run zesuImage netStops 400 addr% B10553 + 0x510c (SF cfg)
sym_run runI3_c050 := run zesuImage netStops 400 addr% B10553 + 0x5180 (SF cfg)
sym_run runI3_c064 := run zesuImage netStops 400 addr% B10553 + 0x5194 (SBK cfg 13 (some 12) 14 (some 12))
sym_run runI3_c0e4 := run zesuImage netStops 400 addr% B10553 + 0x5214 (SF cfg)
sym_run runI3_c120 := run zesuImage netStops 400 addr% B10553 + 0x5250 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
