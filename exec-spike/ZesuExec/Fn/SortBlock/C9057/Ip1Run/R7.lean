import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp70dc8` … `runIp70f10` of `Ip1Runs.lean`, part 7 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp70dc8 := run zesuImage cutPcs 400 addr% B9057 + 0x5570 (SF cfg)
sym_run runIp70e50 := run zesuImage cutPcs 400 addr% B9057 + 0x55f8 (entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else if i = 27 then some (.bin .sub (.ptr 1 0) (ix24 13)) else none) [frameR cfg, elemR] [])
sym_run runIp70ebc := run zesuImage cutPcs 400 addr% B9057 + 0x5664 (entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else if i = 27 then some (.bin .sub (.ptr 1 0) (.bin .sub (.var 22) (.var 21))) else none) [frameR cfg, elemR] [])
sym_run runIp70f10 := run zesuImage cutPcs 400 addr% B9057 + 0x56b8 (SF cfg)

end ZesuExec.Fn.SortBlock.C9057
