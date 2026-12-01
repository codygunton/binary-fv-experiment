import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp71e84` … `runIp71ea0` of `Ip1Runs.lean`, part 12 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp71e84 := run zesuImage cutPcs 400 addr% B9057 + 0x662c (SF cfg)
sym_run runIp71ea0 := run zesuImage cutPcs 400 addr% B9057 + 0x6648 (entryState (fun i => if i = 22 then some (.ptr 0 0) else if i = 23 then some (.ptr 1 11) else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg, elemW] [⟨2, 368, 8, .ptr 3 0⟩])

end ZesuExec.Fn.SortBlock.C9057
