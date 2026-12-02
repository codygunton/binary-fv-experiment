import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp72c6c` … `runIp7305c` of `Ip1Runs.lean`, part 16 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp72c6c := run zesuImage cutPcs 400 addr% B9057 + 0x7414 (SF cfg)
sym_run runIp72c80 := run zesuImage cutPcs 400 addr% B9057 + 0x7428 (SEl 21 20 9)
sym_run runIp72d84 := run zesuImage cutPcs 400 addr% B9057 + 0x752c (SF cfg)
sym_run runIp72dc8 := run zesuImage cutPcs 400 addr% B9057 + 0x7570 (SF cfg)
sym_run runIp72ddc := run zesuImage cutPcs 400 addr% B9057 + 0x7584 (SF cfg)
sym_run runIp72df4 := run zesuImage cutPcs 400 addr% B9057 + 0x759c (SF cfg)
sym_run runIp72e1c := run zesuImage cutPcs 400 addr% B9057 + 0x75c4 (SF cfg)
sym_run runIp72e3c := run zesuImage cutPcs 400 addr% B9057 + 0x75e4 (SF cfg)
sym_run runIp72ebc := run zesuImage cutPcs 400 addr% B9057 + 0x7664 (entryState (fun i => if i = 11 then some (.ptr 0 11) else if i = 12 then some (.ptr 1 11) else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none) [elemW, elemW, frameR cfg] [])
sym_run runIp7305c := run zesuImage cutPcs 400 addr% B9057 + 0x7804 (SF cfg)

end ZesuExec.Fn.SortBlock.C9057
