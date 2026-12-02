import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp72930` … `runIp72c24` of `Ip1Runs.lean`, part 15 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp72930 := run zesuImage cutPcs 400 addr% B9057 + 0x70d8 (SF cfg)
sym_run runIp729d8 := run zesuImage cutPcs 400 addr% B9057 + 0x7180 (entryState (fun i => if i = 1 then some (.bin .sub (.ptr 0 0) (ix24 11)) else if i = 10 then some (.bin .sub (.ptr 1 0) (ix24 11)) else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg] [])
sym_run runIp72be8 := run zesuImage cutPcs 400 addr% B9057 + 0x7390 (SF cfg)
sym_run runIp72c24 := run zesuImage cutPcs 400 addr% B9057 + 0x73cc (SF cfg)

end ZesuExec.Fn.SortBlock.C9057
