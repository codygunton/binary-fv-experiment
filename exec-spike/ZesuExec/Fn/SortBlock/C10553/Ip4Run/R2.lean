import ZesuExec.Fn.SortBlock.C10553.Ip4RunDefs

/-! Runs `runI4c8e4` … `runI4cb9c` of `Ip4Runs.lean`, part 2 of 2; definitions in
`Ip4RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI4c8e4 := run zesuImage netStops 400 addr% B10553 + 0x5a14 (Rotate.SI 17 5)
sym_run runI4c910 := run zesuImage netStops 400 addr% B10553 + 0x5a40 (SF cfg)
sym_run runI4c920 := run zesuImage netStops 400 addr% B10553 + 0x5a50 (SF cfg)
sym_run runI4c934 := run zesuImage netStops 400 addr% B10553 + 0x5a64 (Rotate.SI 15 16)

/-! ## Redistribution, right case (unreachable: `pull[1]` is empty) -/

sym_run runI4c97c := run zesuImage netStops 400 addr% B10553 + 0x5aac (SF cfg)
sym_run runI4c9a8 := run zesuImage netStops 400 addr% B10553 + 0x5ad8 (SF cfg)
sym_run runI4c9c4 := run zesuImage netStops 400 addr% B10553 + 0x5af4 (SF cfg)
sym_run runI4c9f0 := run zesuImage netStops 400 addr% B10553 + 0x5b20 (SF cfg)
sym_run runI4ca18 := run zesuImage netStops 400 addr% B10553 + 0x5b48 (SF cfg)
sym_run runI4ca2c := run zesuImage netStops 400 addr% B10553 + 0x5b5c (SF cfg)
sym_run runI4ca4c := run zesuImage netStops 400 addr% B10553 + 0x5b7c (SF cfg)
sym_run runI4ca70 := run zesuImage netStops 400 addr% B10553 + 0x5ba0 (SF cfg)
sym_run runI4ca90 := run zesuImage netStops 400 addr% B10553 + 0x5bc0 (SF cfg)
sym_run runI4cae0 := run zesuImage netStops 400 addr% B10553 + 0x5c10 (SF cfg)
sym_run runI4caf4 := run zesuImage netStops 400 addr% B10553 + 0x5c24 (Rotate.SI 5 6)
sym_run runI4cb20 := run zesuImage netStops 400 addr% B10553 + 0x5c50 (SF cfg)
sym_run runI4cb38 := run zesuImage netStops 400 addr% B10553 + 0x5c68 (SF cfg)
sym_run runI4cb4c := run zesuImage netStops 400 addr% B10553 + 0x5c7c (Rotate.SI 17 5)
sym_run runI4cb78 := run zesuImage netStops 400 addr% B10553 + 0x5ca8 (SF cfg)
sym_run runI4cb88 := run zesuImage netStops 400 addr% B10553 + 0x5cb8 (SF cfg)
sym_run runI4cb9c := run zesuImage netStops 400 addr% B10553 + 0x5ccc (Rotate.SI 16 17)

end ZesuExec.Fn.SortBlock.C10553
