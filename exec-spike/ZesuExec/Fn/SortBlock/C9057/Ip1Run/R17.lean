import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp73064` … `runIp7331c` of `Ip1Runs.lean`, part 17 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp73064 := run zesuImage cutPcs 400 addr% B9057 + 0x780c (SF cfg)
sym_run runIp73074 := run zesuImage cutPcs 400 addr% B9057 + 0x781c (entryState (fun i => if i = 19 then some (.ptr 0 0) else if i = 2 then some (.ptr 1 0) else if i = 8 then some (.ptr 1 cfg.fs) else none) [⟨some 48, 1, true⟩, frameR cfg] [])
sym_run runIp7317c := run zesuImage cutPcs 400 addr% B9057 + 0x7924 (SF cfg)
sym_run runIp73188 := run zesuImage cutPcs 400 addr% B9057 + 0x7930 (SF cfg)
sym_run runIp731a8 := run zesuImage cutPcs 400 addr% B9057 + 0x7950 (SPl)
sym_run runIp731e4 := run zesuImage cutPcs 400 addr% B9057 + 0x798c (SF cfg)
sym_run runIp73238 := run zesuImage cutPcs 400 addr% B9057 + 0x79e0 (entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else if i = 12 then some (.ptr 0 12680) else if i = 27 then some (.bin .sub (.ptr 1 0) (ix24 13)) else none) [frameR cfg, elemR] [])
sym_run runIp732a8 := run zesuImage cutPcs 400 addr% B9057 + 0x7a50 (SF cfg)
sym_run runIp732c8 := run zesuImage cutPcs 400 addr% B9057 + 0x7a70 (SF cfg)
sym_run runIp732ec := run zesuImage cutPcs 400 addr% B9057 + 0x7a94 (SF cfg)
sym_run runIp7331c := run zesuImage cutPcs 400 addr% B9057 + 0x7ac4 (SF cfg)

end ZesuExec.Fn.SortBlock.C9057
