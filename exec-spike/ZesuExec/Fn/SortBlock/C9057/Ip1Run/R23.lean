import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp70fe4_a3` … `runIp70fe4_a3` of `Ip1Runs.lean`, part 23 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp70fe4_a3 := run zesuImage cutPcs 400 addr% B9057 + 0x578c (entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else if i = 1 then some (.bin .sub (.ptr 1 0) (ix24 10)) else if i = 11 then some (.ptr 1 11) else if i = 21 then some (.ptr 2 0) else none) [frameR cfg, elemW, elemW, elemW] [⟨0, 384, 8, .ptr 3 0⟩])

end ZesuExec.Fn.SortBlock.C9057
