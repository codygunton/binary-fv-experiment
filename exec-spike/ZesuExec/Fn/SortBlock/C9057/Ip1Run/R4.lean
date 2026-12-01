import ZesuExec.Fn.SortBlock.C9057.Ip1RunDefs

/-! Runs `runIp701c4` … `runIp70420` of `Ip1Runs.lean`, part 4 of 23; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runIp701c4 := run zesuImage cutPcs 400 addr% B9057 + 0x496c (SF cfg)
sym_run runIp70208 := run zesuImage cutPcs 400 addr% B9057 + 0x49b0 (SF cfg)
sym_run runIp70340 := run zesuImage cutPcs 400 addr% B9057 + 0x4ae8 (SF cfg)
sym_run runIp70390 := run zesuImage cutPcs 400 addr% B9057 + 0x4b38 (SF cfg)
sym_run runIp70420 := run zesuImage cutPcs 400 addr% B9057 + 0x4bc8 (SSw 12 12 10 11)

end ZesuExec.Fn.SortBlock.C9057
