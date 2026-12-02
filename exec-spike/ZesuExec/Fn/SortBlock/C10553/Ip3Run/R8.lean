import ZesuExec.Fn.SortBlock.C10553.Ip3RunDefs

/-! Runs `runI3_c150` … `runI3_c554` of `Ip3Runs.lean`, part 8 of 8; definitions in
`Ip3RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI3_c150 := run zesuImage netStops 400 addr% B10553 + 0x5280 (SF cfg)
sym_run runI3_c164 := run zesuImage netStops 400 addr% B10553 + 0x5294 (SF cfg)
sym_run runI3_c180 := run zesuImage netStops 400 addr% B10553 + 0x52b0 (SF cfg)
sym_run runI3_c1a4 := run zesuImage netStops 400 addr% B10553 + 0x52d4 (SF cfg)
sym_run runI3_c254 := run zesuImage netStops 400 addr% B10553 + 0x5384 (SF cfg)
sym_run runI3_c280 := run zesuImage netStops 400 addr% B10553 + 0x53b0 (SF cfg)
sym_run runI3_c2f0 := run zesuImage netStops 400 addr% B10553 + 0x5420 (SF cfg)
sym_run runI3_c360 := run zesuImage netStops 400 addr% B10553 + 0x5490 (SF cfg)
sym_run runI3_c380 := run zesuImage netStops 400 addr% B10553 + 0x54b0 (SF cfg)
sym_run runI3_c39c := run zesuImage netStops 400 addr% B10553 + 0x54cc (SBK cfg 12 none 11 none)
sym_run runI3_c430 := run zesuImage netStops 400 addr% B10553 + 0x5560 (SBK cfg 10 none 25 none)
sym_run runI3_c500 := run zesuImage netStops 400 addr% B10553 + 0x5630 (SF cfg)
sym_run runI3_c540 := run zesuImage netStops 400 addr% B10553 + 0x5670 (SF cfg)
sym_run runI3_c554 := run zesuImage netStops 400 addr% B10553 + 0x5684 (SBK cfg 17 none 16 none)

end ZesuExec.Fn.SortBlock.C10553
