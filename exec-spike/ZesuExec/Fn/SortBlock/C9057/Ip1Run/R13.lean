import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp72264` … `runIp7242c` of `Ip1Runs.lean`, part 13 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp72264 := run zesuImage cutPcs 400 addr% B9057 + 0x6a0c (SSw 12 11 11 11)
sym_run runIp7242c := run zesuImage cutPcs 400 addr% B9057 + 0x6bd4 (entryState (fun i => if i = 11 then some (.bin .sub (.ptr 0 0) (ix24 14)) else if i = 10 then some (.bin .sub (.ptr 1 0) (.bin .sub (.bin .sll (.bin .xor (.var 14) (.lit 18446744073709551615)) (.lit 5)) (.bin .sll (.bin .xor (.var 14) (.lit 18446744073709551615)) (.lit 3)))) else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg] [])

end ZesuExec.Fn.SortBlock.C9057
