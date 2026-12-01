import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp73638` … `runIp73784` of `Ip1Runs.lean`, part 19 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp73638 := run zesuImage cutPcs 400 addr% B9057 + 0x7de0 (SSw 11 12 10 11)
sym_run runIp73784 := run zesuImage cutPcs 400 addr% B9057 + 0x7f2c (SF cfg)

end ZesuExec.Fn.SortBlock.C9057
