import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp71a74` … `runIp71e2c` of `Ip1Runs.lean`, part 11 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp71a74 := run zesuImage cutPcs 400 addr% B9057 + 0x621c (entryState (fun i => if i = 11 then some (.ptr 0 ((11 : Nat) : Int)) else if i = 1 then some (.bin .sub (.ptr 1 0) (ix24 10)) else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg] [])
sym_run runIp71c48 := run zesuImage cutPcs 400 addr% B9057 + 0x63f0 (entryState (fun i => if i = 12 then some (.ptr 0 ((11 : Nat) : Int)) else if i = 11 then some (.bin .sub (.ptr 1 0) (ix24 10)) else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg] [])
sym_run runIp71e2c := run zesuImage cutPcs 400 addr% B9057 + 0x65d4 (SF cfg)

end ZesuExec.Fn.SortBlock.C9057
