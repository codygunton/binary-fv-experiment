import ZesuExec.Fn.SortBlock.C10553.Ip1RunDefs

/-! Runs `runI1f2c` … `runI4be4` of `Ip1Runs.lean`, part 2 of 4; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI1f2c := run zesuImage netStops 400 addr% B10553 + 0x305c (SF cfg)
sym_run runI1f48 := run zesuImage netStops 400 addr% B10553 + 0x3078 (SF cfg)
sym_run runI1f88 := run zesuImage netStops 400 addr% B10553 + 0x30b8 (SF cfg)
sym_run runI1fa0 := run zesuImage netStops 400 addr% B10553 + 0x30d0 (SF cfg)
sym_run runI1fc0 := run zesuImage netStops 400 addr% B10553 + 0x30f0 (SF cfg)
sym_run runI1fe8 := run zesuImage netStops 400 addr% B10553 + 0x3118 (SF cfg)
sym_run runI1ffc := run zesuImage netStops 400 addr% B10553 + 0x312c (SF cfg)
sym_run runI201c := run zesuImage netStops 400 addr% B10553 + 0x314c (SF cfg)
sym_run runI2040 := run zesuImage netStops 400 addr% B10553 + 0x3170 (SF cfg)
sym_run runI2060 := run zesuImage netStops 400 addr% B10553 + 0x3190 (SF cfg)
sym_run runI2120 := run zesuImage netStops 400 addr% B10553 + 0x3250 (SF cfg)
sym_run runI215c := run zesuImage netStops 400 addr% B10553 + 0x328c SFp
sym_run runI2250 := run zesuImage netStops 400 addr% B10553 + 0x3380 (SF cfg)
sym_run runI25f4 := run zesuImage netStops 400 addr% B10553 + 0x3724 (SF cfg)
sym_run runI2600 := run zesuImage netStops 400 addr% B10553 + 0x3730 (SF cfg)
sym_run runI4be4 := run zesuImage netStops 400 addr% B10553 + 0x5d14 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
