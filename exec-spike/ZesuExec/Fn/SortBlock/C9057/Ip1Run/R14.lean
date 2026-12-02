import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp72620` … `runIp727d0` of `Ip1Runs.lean`, part 14 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp72620 := run zesuImage cutPcs 400 addr% B9057 + 0x6dc8 (entryState (fun i => if i = 10 then some (.bin .sub (.ptr 0 0) (ix24 16)) else if i = 17 then some (.ptr 1 12) else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg] [])
sym_run runIp72780 := run zesuImage cutPcs 400 addr% B9057 + 0x6f28 (SF cfg)
sym_run runIp727d0 := run zesuImage cutPcs 400 addr% B9057 + 0x6f78 (entryState (fun i => if i = 10 then some (.bin .sub (.ptr 0 0) (ix24 15)) else if i = 12 then some (.ptr 1 12) else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg] [])

end ZesuExec.Fn.SortBlock.C9057
