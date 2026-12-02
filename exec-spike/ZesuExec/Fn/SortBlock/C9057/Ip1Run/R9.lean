import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp71328` … `runIp7133c` of `Ip1Runs.lean`, part 9 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp71328 := run zesuImage cutPcs 400 addr% B9057 + 0x5ad0 (SF cfg)
sym_run runIp7133c := run zesuImage cutPcs 400 addr% B9057 + 0x5ae4 (SEl 22 21 9)

end ZesuExec.Fn.SortBlock.C9057
