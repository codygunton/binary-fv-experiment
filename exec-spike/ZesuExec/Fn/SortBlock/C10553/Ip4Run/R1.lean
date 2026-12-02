import ZesuExec.Fn.SortBlock.C10553.Ip4RunDefs

/-! Runs `runI4c5d0` … `runI4c8d0` of `Ip4Runs.lean`, part 1 of 2; definitions in
`Ip4RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI4c5d0 := run zesuImage netStops 400 addr% B10553 + 0x5700 (SF cfg)
sym_run runI4c5f0 := run zesuImage netStops 400 addr% B10553 + 0x5720 (SF cfg)
sym_run runI4c610 := run zesuImage netStops 400 addr% B10553 + 0x5740 (SF cfg)
sym_run runI4c62c := run zesuImage netStops 400 addr% B10553 + 0x575c (SWd cfg 11 0 1)

/-! ## Redistribution, left case -/

sym_run runI4c654 := run zesuImage netStops 400 addr% B10553 + 0x5784 (SF cfg)
sym_run runI4c66c := run zesuImage netStops 400 addr% B10553 + 0x579c (SF cfg)
sym_run runI4c68c := run zesuImage netStops 400 addr% B10553 + 0x57bc SPull
sym_run runI4c6d8 := run zesuImage netStops 400 addr% B10553 + 0x5808 (SF cfg)
sym_run runI4c708 := run zesuImage netStops 400 addr% B10553 + 0x5838 (SF cfg)
sym_run runI4c728 := run zesuImage netStops 400 addr% B10553 + 0x5858 (SF cfg)
sym_run runI4c76c := run zesuImage netStops 400 addr% B10553 + 0x589c (SF cfg)
sym_run runI4c790 := run zesuImage netStops 400 addr% B10553 + 0x58c0 (SF cfg)
sym_run runI4c7c8 := run zesuImage netStops 400 addr% B10553 + 0x58f8 (SF cfg)
sym_run runI4c7e8 := run zesuImage netStops 400 addr% B10553 + 0x5918 (SF cfg)
sym_run runI4c80c := run zesuImage netStops 400 addr% B10553 + 0x593c (SF cfg)
sym_run runI4c82c := run zesuImage netStops 400 addr% B10553 + 0x595c (SF cfg)
sym_run runI4c84c := run zesuImage netStops 400 addr% B10553 + 0x597c (SF cfg)
sym_run runI4c870 := run zesuImage netStops 400 addr% B10553 + 0x59a0 (SF cfg)
sym_run runI4c884 := run zesuImage netStops 400 addr% B10553 + 0x59b4 (Rotate.SI 16 17)
sym_run runI4c8b0 := run zesuImage netStops 400 addr% B10553 + 0x59e0 (SF cfg)
sym_run runI4c8d0 := run zesuImage netStops 400 addr% B10553 + 0x5a00 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
