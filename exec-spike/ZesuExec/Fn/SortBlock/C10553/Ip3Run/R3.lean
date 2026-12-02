import ZesuExec.Fn.SortBlock.C10553.Ip3RunDefs

/-! Runs `runI3_b300` … `runI3_b410` of `Ip3Runs.lean`, part 3 of 8; definitions in
`Ip3RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI3_b300 := run zesuImage netStops 400 addr% B10553 + 0x4430 (SF cfg)
sym_run runI3_b33c := run zesuImage netStops 400 addr% B10553 + 0x446c (SF cfg)
sym_run runI3_b380 := run zesuImage netStops 400 addr% B10553 + 0x44b0 (SF cfg)
sym_run runI3_b3a0 := run zesuImage netStops 400 addr% B10553 + 0x44d0 (SF cfg)
sym_run runI3_b3c0 := run zesuImage netStops 400 addr% B10553 + 0x44f0 (SF cfg)
sym_run runI3_b410 := run zesuImage netStops 400 addr% B10553 + 0x4540 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
