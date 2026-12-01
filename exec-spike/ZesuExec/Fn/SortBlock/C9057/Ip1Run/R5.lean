import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp705e0` … `runIp70970` of `Ip1Runs.lean`, part 5 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp705e0 := run zesuImage cutPcs 400 addr% B9057 + 0x4d88 (SSw 11 12 12 11)
sym_run runIp7078c := run zesuImage cutPcs 400 addr% B9057 + 0x4f34 (SSw 18 12 10 11)
sym_run runIp708f8 := run zesuImage cutPcs 400 addr% B9057 + 0x50a0 (SF cfg)
sym_run runIp70970 := run zesuImage cutPcs 400 addr% B9057 + 0x5118 (entryState (fun i => if i = 27 then some (.bin .sub (.ptr 0 0) (.bin .sub (.bin .sll (.var 12) (.lit 5)) (.bin .sll (.var 12) (.lit 3)))) else if i = 11 then some (.ptr 1 11) else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg] [])

end ZesuExec.Fn.SortBlock.C9057
