import ZesuExec.Fn.SortBlock.C10553.Ip1RunDefs

/-! Runs `runI1b2c` … `runI1e30` of `Ip1Runs.lean`, part 1 of 4; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI1b2c := run zesuImage netStops 400 addr% B10553 + 0x2c5c (SF cfg)
sym_run runI1b40 := run zesuImage netStops 400 addr% B10553 + 0x2c70 (SF cfg)
sym_run runI1bb8 := run zesuImage netStops 400 addr% B10553 + 0x2ce8 (SF cfg)
sym_run runI1c48 := run zesuImage netStops 400 addr% B10553 + 0x2d78 (SF cfg)
sym_run runI1c54 := run zesuImage netStops 400 addr% B10553 + 0x2d84 (SF cfg)
sym_run runI1c70 := run zesuImage netStops 400 addr% B10553 + 0x2da0 (SF cfg)
sym_run runI1cd8 := run zesuImage netStops 400 addr% B10553 + 0x2e08 (SF cfg)
sym_run runI1cf0 := run zesuImage netStops 400 addr% B10553 + 0x2e20 (SF cfg)
sym_run runI1d10 := run zesuImage netStops 400 addr% B10553 + 0x2e40 (SF cfg)
sym_run runI1d34 := run zesuImage netStops 400 addr% B10553 + 0x2e64 (SF cfg)
sym_run runI1d4c := run zesuImage netStops 400 addr% B10553 + 0x2e7c (SF cfg)
sym_run runI1d6c := run zesuImage netStops 400 addr% B10553 + 0x2e9c (SF cfg)
sym_run runI1d94 := run zesuImage netStops 400 addr% B10553 + 0x2ec4 (SF cfg)
sym_run runI1db4 := run zesuImage netStops 400 addr% B10553 + 0x2ee4 (SF cfg)
sym_run runI1dec := run zesuImage netStops 400 addr% B10553 + 0x2f1c (SF cfg)
sym_run runI1e30 := run zesuImage netStops 400 addr% B10553 + 0x2f60 SFt

end ZesuExec.Fn.SortBlock.C10553
