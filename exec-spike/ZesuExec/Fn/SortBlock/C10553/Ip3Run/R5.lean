import ZesuExec.Fn.SortBlock.C10553.Ip3RunDefs

/-! Runs `runI3_b644` … `runI3_b964` of `Ip3Runs.lean`, part 5 of 8; definitions in
`Ip3RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI3_b644 := run zesuImage netStops 400 addr% B10553 + 0x4774 (SF cfg)
sym_run runI3_b678 := run zesuImage netStops 400 addr% B10553 + 0x47a8 (SF cfg)
sym_run runI3_b69c := run zesuImage netStops 400 addr% B10553 + 0x47cc (SF cfg)
sym_run runI3_b6bc := run zesuImage netStops 400 addr% B10553 + 0x47ec (SF cfg)
sym_run runI3_b6d0 := run zesuImage netStops 400 addr% B10553 + 0x4800 (SF cfg)
sym_run runI3_b6f0 := run zesuImage netStops 400 addr% B10553 + 0x4820 (SF cfg)
sym_run runI3_b748 := run zesuImage netStops 400 addr% B10553 + 0x4878 (SF cfg)
sym_run runI3_b75c := run zesuImage netStops 400 addr% B10553 + 0x488c (SBK cfg 5 none 17 none)
sym_run runI3_b7a8 := run zesuImage netStops 400 addr% B10553 + 0x48d8 (SF cfg)
sym_run runI3_b7bc := run zesuImage netStops 400 addr% B10553 + 0x48ec (SBK cfg 5 none 17 none)
sym_run runI3_b7e8 := run zesuImage netStops 400 addr% B10553 + 0x4918 (SF cfg)
sym_run runI3_b7f8 := run zesuImage netStops 400 addr% B10553 + 0x4928 (SF cfg)
sym_run runI3_b80c := run zesuImage netStops 400 addr% B10553 + 0x493c (SBK cfg 16 none 15 none)
sym_run runI3_b838 := run zesuImage netStops 400 addr% B10553 + 0x4968 (SF cfg)
sym_run runI3_b85c := run zesuImage netStops 400 addr% B10553 + 0x498c (SF cfg)
sym_run runI3_b86c := run zesuImage netStops 400 addr% B10553 + 0x499c (SF cfg)
sym_run runI3_b88c := run zesuImage netStops 400 addr% B10553 + 0x49bc (SF cfg)
sym_run runI3_b92c := run zesuImage netStops 400 addr% B10553 + 0x4a5c (SF cfg)
sym_run runI3_b958 := run zesuImage netStops 400 addr% B10553 + 0x4a88 (SF cfg)
sym_run runI3_b964 := run zesuImage netStops 400 addr% B10553 + 0x4a94 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
