import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp6f524` … `runIp7030c` of `Ip1Runs.lean`, part 3 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp6f524 := run zesuImage cutPcs 400 addr% B9057 + 0x3ccc (SSw 15 11 16 23)
sym_run runIp6f670 := run zesuImage cutPcs 400 addr% B9057 + 0x3e18 (SF cfg)
sym_run runIp6f6d8 := run zesuImage cutPcs 400 addr% B9057 + 0x3e80 (SSw 11 11 10 23)
sym_run runIp70258 := run zesuImage cutPcs 400 addr% B9057 + 0x4a00 (SF cfg)
sym_run runIp70214 := run zesuImage cutPcs 400 addr% B9057 + 0x49bc (SF cfg)
sym_run runIp7030c := run zesuImage cutPcs 400 addr% B9057 + 0x4ab4 (SF cfg)

end ZesuExec.Fn.SortBlock.C9057
