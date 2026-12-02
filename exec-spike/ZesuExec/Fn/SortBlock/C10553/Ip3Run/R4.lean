import ZesuExec.Fn.SortBlock.C10553.Ip3RunDefs

/-! Runs `runI3_b43c` … `runI3_b62c` of `Ip3Runs.lean`, part 4 of 8; definitions in
`Ip3RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI3_b43c := run zesuImage netStops 400 addr% B10553 + 0x456c (SF cfg)
sym_run runI3_b450a := run zesuImage netStops 400 addr% B10553 + 0x4580 (SBK cfg 13 (some 12) 14 none)
sym_run runI3_b450b := run zesuImage netStops 400 addr% B10553 + 0x4580 (SB1 cfg 13 (some 12) 14)
sym_run runI3_b48c := run zesuImage netStops 400 addr% B10553 + 0x45bc (SBK cfg 20 (some 10) 11 none)
sym_run runI3_b4fc := run zesuImage netStops 400 addr% B10553 + 0x462c (SF cfg)
sym_run runI3_b540 := run zesuImage netStops 400 addr% B10553 + 0x4670 (SF cfg)
sym_run runI3_b554 := run zesuImage netStops 400 addr% B10553 + 0x4684 (SF cfg)
sym_run runI3_b570 := run zesuImage netStops 400 addr% B10553 + 0x46a0 (SF cfg)
sym_run runI3_b594 := run zesuImage netStops 400 addr% B10553 + 0x46c4 (SF cfg)
sym_run runI3_b62c := run zesuImage netStops 400 addr% B10553 + 0x475c (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
