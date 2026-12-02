import ZesuExec.Fn.SortBlock.C10553.Ip3RunDefs

/-! Runs `runI3_b0c8` … `runI3_b2b4` of `Ip3Runs.lean`, part 2 of 8; definitions in
`Ip3RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI3_b0c8 := run zesuImage netStops 400 addr% B10553 + 0x41f8 (SF cfg)
sym_run runI3_b0f0 := run zesuImage netStops 400 addr% B10553 + 0x4220 (SF cfg)
sym_run runI3_b114 := run zesuImage netStops 400 addr% B10553 + 0x4244 (SF cfg)
sym_run runI3_b134 := run zesuImage netStops 400 addr% B10553 + 0x4264 (SF cfg)
sym_run runI3_b148 := run zesuImage netStops 400 addr% B10553 + 0x4278 (SF cfg)
sym_run runI3_b168 := run zesuImage netStops 400 addr% B10553 + 0x4298 (SF cfg)
sym_run runI3_b19c := run zesuImage netStops 400 addr% B10553 + 0x42cc (SF cfg)
sym_run runI3_b1cc := run zesuImage netStops 400 addr% B10553 + 0x42fc (SF cfg)
sym_run runI3_b1dc := run zesuImage netStops 400 addr% B10553 + 0x430c (SF cfg)
sym_run runI3_b1fc := run zesuImage netStops 400 addr% B10553 + 0x432c (SF cfg)
sym_run runI3_b258 := run zesuImage netStops 400 addr% B10553 + 0x4388 (SF cfg)
sym_run runI3_b29c := run zesuImage netStops 400 addr% B10553 + 0x43cc (SF cfg)
sym_run runI3_b2b4 := run zesuImage netStops 400 addr% B10553 + 0x43e4 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
