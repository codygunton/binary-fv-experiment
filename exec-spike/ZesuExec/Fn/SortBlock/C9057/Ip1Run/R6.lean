import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp70b0c` … `runIp70d90` of `Ip1Runs.lean`, part 6 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp70b0c := run zesuImage cutPcs 400 addr% B9057 + 0x52b4 (SF cfg)
sym_run runIp70b38 := run zesuImage cutPcs 400 addr% B9057 + 0x52e0 (SF cfg)
sym_run runIp70b98 := run zesuImage cutPcs 400 addr% B9057 + 0x5340 (SSw 21 11 11 11)
sym_run runIp70ce8 := run zesuImage cutPcs 400 addr% B9057 + 0x5490 (SF cfg)
sym_run runIp70d90 := run zesuImage cutPcs 400 addr% B9057 + 0x5538 (SF cfg)

end ZesuExec.Fn.SortBlock.C9057
