import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp6ee2c` … `runIp6f498` of `Ip1Runs.lean`, part 2 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp6ee2c := run zesuImage cutPcs 400 addr% B9057 + 0x35d4 (SPl)
sym_run runIp6ee84 := run zesuImage cutPcs 400 addr% B9057 + 0x362c (SPd)
sym_run runIp6eef8 := run zesuImage cutPcs 400 addr% B9057 + 0x36a0 (SEj)
sym_run runIp6ef48 := run zesuImage cutPcs 400 addr% B9057 + 0x36f0 (SF cfg)
sym_run runIp6ef6c := run zesuImage cutPcs 400 addr% B9057 + 0x3714 (SF cfg)
sym_run runIp6efd4 := run zesuImage cutPcs 400 addr% B9057 + 0x377c (SF cfg)
sym_run runIp6f004 := run zesuImage cutPcs 400 addr% B9057 + 0x37ac (SF cfg)
sym_run runIp6f498 := run zesuImage cutPcs 400 addr% B9057 + 0x3c40 (SF cfg)

end ZesuExec.Fn.SortBlock.C9057
