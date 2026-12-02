import ZesuExec.Fn.SortBlock.C10553.Ip3RunDefs

/-! Runs `runI3_adac` … `runI3_b09c` of `Ip3Runs.lean`, part 1 of 8; definitions in
`Ip3RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI3_adac := run zesuImage netStops 400 addr% B10553 + 0x3edc (SF cfg)
sym_run runI3_add0 := run zesuImage netStops 400 addr% B10553 + 0x3f00 (SF cfg)
sym_run runI3_adfc := run zesuImage netStops 400 addr% B10553 + 0x3f2c (SF cfg)
sym_run runI3_aed0 := run zesuImage netStops 400 addr% B10553 + 0x4000 (SF cfg)
sym_run runI3_af2c := run zesuImage netStops 400 addr% B10553 + 0x405c (SF cfg)
sym_run runI3_af6c := run zesuImage netStops 400 addr% B10553 + 0x409c (SF cfg)
sym_run runI3_af88 := run zesuImage netStops 400 addr% B10553 + 0x40b8 (SF cfg)
sym_run runI3_afd4 := run zesuImage netStops 400 addr% B10553 + 0x4104 (SF cfg)
sym_run runI3_afe4 := run zesuImage netStops 400 addr% B10553 + 0x4114 (SBK cfg 14 (some 13) 15 none)
sym_run runI3_b020 := run zesuImage netStops 400 addr% B10553 + 0x4150 (SF cfg)
sym_run runI3_b048 := run zesuImage netStops 400 addr% B10553 + 0x4178 (SF cfg)
sym_run runI3_b07c := run zesuImage netStops 400 addr% B10553 + 0x41ac (SF cfg)
sym_run runI3_b09c := run zesuImage netStops 400 addr% B10553 + 0x41cc (SBK cfg 15 none 14 none)

end ZesuExec.Fn.SortBlock.C10553
