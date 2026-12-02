import ZesuExec.Fn.DTF.RunDefs

/-! Runs `run_1564` … `run_1fe0` of `Runs.lean`, part 2 of 3; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run run_1564 := run zesuImage cutPcs 300 addr% DTF + 0x1564 (stateAt addr% DTF + 0x1564)
sym_run run_1598 := run zesuImage cutPcs 300 addr% DTF + 0x1598 (stateAt addr% DTF + 0x1598)
sym_run run_15dc := run zesuImage cutPcs 300 addr% DTF + 0x15dc (stateAt addr% DTF + 0x15dc)
sym_run run_1604 := run zesuImage cutPcs 300 addr% DTF + 0x1604 (stateAt addr% DTF + 0x1604)
sym_run run_1654 := run zesuImage cutPcs 300 addr% DTF + 0x1654 (stateAt addr% DTF + 0x1654)
sym_run run_16c0 := run zesuImage cutPcs 300 addr% DTF + 0x16c0 (stateAt addr% DTF + 0x16c0)
sym_run run_1718 := run zesuImage cutPcs 300 addr% DTF + 0x1718 (stateAt addr% DTF + 0x1718)
sym_run run_1778 := run zesuImage cutPcs 300 addr% DTF + 0x1778 (stateAt addr% DTF + 0x1778)
sym_run run_178c := run zesuImage cutPcs 300 addr% DTF + 0x178c (stateAt addr% DTF + 0x178c)
sym_run run_17c0 := run zesuImage cutPcs 300 addr% DTF + 0x17c0 (stateAt addr% DTF + 0x17c0)
sym_run run_1834 := run zesuImage cutPcs 300 addr% DTF + 0x1834 (stateAt addr% DTF + 0x1834)
sym_run run_1848 := run zesuImage cutPcs 300 addr% DTF + 0x1848 (stateAt addr% DTF + 0x1848)
sym_run run_187c := run zesuImage cutPcs 300 addr% DTF + 0x187c (stateAt addr% DTF + 0x187c)
sym_run run_18c0 := run zesuImage cutPcs 300 addr% DTF + 0x18c0 (stateAt addr% DTF + 0x18c0)
sym_run run_18e8 := run zesuImage cutPcs 300 addr% DTF + 0x18e8 (stateAt addr% DTF + 0x18e8)
sym_run run_193c := run zesuImage cutPcs 300 addr% DTF + 0x193c (stateAt addr% DTF + 0x193c)
sym_run run_19a4 := run zesuImage cutPcs 300 addr% DTF + 0x19a4 (stateAt addr% DTF + 0x19a4)
sym_run run_19b8 := run zesuImage cutPcs 300 addr% DTF + 0x19b8 (stateAt addr% DTF + 0x19b8)
sym_run run_19ec := run zesuImage cutPcs 300 addr% DTF + 0x19ec (stateAt addr% DTF + 0x19ec)
sym_run run_1a48 := run zesuImage cutPcs 300 addr% DTF + 0x1a48 (stateAt addr% DTF + 0x1a48)
sym_run run_1aa0 := run zesuImage cutPcs 300 addr% DTF + 0x1aa0 (stateAt addr% DTF + 0x1aa0)
sym_run run_1af8 := run zesuImage cutPcs 300 addr% DTF + 0x1af8 (stateAt addr% DTF + 0x1af8)
sym_run run_1b58 := run zesuImage cutPcs 300 addr% DTF + 0x1b58 (stateAt addr% DTF + 0x1b58)
sym_run run_1ba0 := run zesuImage cutPcs 300 addr% DTF + 0x1ba0 (stateAt addr% DTF + 0x1ba0)
sym_run run_1bb4 := run zesuImage cutPcs 300 addr% DTF + 0x1bb4 (stateAt addr% DTF + 0x1bb4)
sym_run run_1c10 := run zesuImage cutPcs 300 addr% DTF + 0x1c10 (stateAt addr% DTF + 0x1c10)
sym_run run_1c2c := run zesuImage cutPcs 300 addr% DTF + 0x1c2c (stateAt addr% DTF + 0x1c2c)
sym_run run_1c74 := run zesuImage cutPcs 300 addr% DTF + 0x1c74 (stateAt addr% DTF + 0x1c74)
sym_run run_1ca4 := run zesuImage cutPcs 300 addr% DTF + 0x1ca4 (stateAt addr% DTF + 0x1ca4)
sym_run run_1ce8 := run zesuImage cutPcs 300 addr% DTF + 0x1ce8 (stateAt addr% DTF + 0x1ce8)
sym_run run_1d10 := run zesuImage cutPcs 300 addr% DTF + 0x1d10 (stateAt addr% DTF + 0x1d10)
sym_run run_1d68 := run zesuImage cutPcs 300 addr% DTF + 0x1d68 (stateAt addr% DTF + 0x1d68)
sym_run run_1dd8 := run zesuImage cutPcs 300 addr% DTF + 0x1dd8 (stateAt addr% DTF + 0x1dd8)
sym_run run_1de4 := run zesuImage cutPcs 300 addr% DTF + 0x1de4 (stateAt addr% DTF + 0x1de4)
sym_run run_1e00 := run zesuImage cutPcs 300 addr% DTF + 0x1e00 (stateAt addr% DTF + 0x1e00)
sym_run run_1e44 := run zesuImage cutPcs 300 addr% DTF + 0x1e44 (stateAt addr% DTF + 0x1e44)
sym_run run_1e6c := run zesuImage cutPcs 300 addr% DTF + 0x1e6c (stateAt addr% DTF + 0x1e6c)
sym_run run_1ec0 := run zesuImage cutPcs 300 addr% DTF + 0x1ec0 (stateAt addr% DTF + 0x1ec0)
sym_run run_1f10 := run zesuImage cutPcs 300 addr% DTF + 0x1f10 (stateAt addr% DTF + 0x1f10)
sym_run run_1f14 := run zesuImage cutPcs 300 addr% DTF + 0x1f14 (stateAt addr% DTF + 0x1f14)
sym_run run_1f28 := run zesuImage cutPcs 300 addr% DTF + 0x1f28 (stateAt addr% DTF + 0x1f28)
sym_run run_1fc4 := run zesuImage cutPcs 300 addr% DTF + 0x1fc4 (stateAt addr% DTF + 0x1fc4)
sym_run run_1fe0 := run zesuImage cutPcs 300 addr% DTF + 0x1fe0 (stateAt addr% DTF + 0x1fe0)

end ZesuExec.Fn.DTF
