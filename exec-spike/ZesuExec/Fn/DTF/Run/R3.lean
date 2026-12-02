import ZesuExec.Fn.DTF.RunDefs

/-! Runs `run_2020` … `run_2bc8` of `Runs.lean`, part 3 of 3; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run run_2020 := run zesuImage cutPcs 300 addr% DTF + 0x2020 (stateAt addr% DTF + 0x2020)
sym_run run_2068 := run zesuImage cutPcs 300 addr% DTF + 0x2068 (stateAt addr% DTF + 0x2068)
sym_run run_20f4 := run zesuImage cutPcs 300 addr% DTF + 0x20f4 (stateAt addr% DTF + 0x20f4)
sym_run run_2148 := run zesuImage cutPcs 300 addr% DTF + 0x2148 (stateAt addr% DTF + 0x2148)
sym_run run_2184 := run zesuImage cutPcs 300 addr% DTF + 0x2184 (stateAt addr% DTF + 0x2184)
sym_run run_21c8 := run zesuImage cutPcs 300 addr% DTF + 0x21c8 (stateAt addr% DTF + 0x21c8)
sym_run run_2204 := run zesuImage cutPcs 300 addr% DTF + 0x2204 (stateAt addr% DTF + 0x2204)
sym_run run_2248 := run zesuImage cutPcs 300 addr% DTF + 0x2248 (stateAt addr% DTF + 0x2248)
sym_run run_2290 := run zesuImage cutPcs 300 addr% DTF + 0x2290 (stateAt addr% DTF + 0x2290)
sym_run run_2314 := run zesuImage cutPcs 300 addr% DTF + 0x2314 (stateAt addr% DTF + 0x2314)
sym_run run_235c := run zesuImage cutPcs 300 addr% DTF + 0x235c (stateAt addr% DTF + 0x235c)
sym_run run_249c := run zesuImage cutPcs 300 addr% DTF + 0x249c (stateAt addr% DTF + 0x249c)
sym_run run_24b8 := run zesuImage cutPcs 300 addr% DTF + 0x24b8 (stateAt addr% DTF + 0x24b8)
sym_run run_24bc := run zesuImage cutPcs 300 addr% DTF + 0x24bc (stateAt addr% DTF + 0x24bc)
sym_run run_24fc := run zesuImage cutPcs 300 addr% DTF + 0x24fc (stateAt addr% DTF + 0x24fc)
sym_run run_2510 := run zesuImage cutPcs 300 addr% DTF + 0x2510 (stateAt addr% DTF + 0x2510)
sym_run run_252c := run zesuImage cutPcs 300 addr% DTF + 0x252c (stateAt addr% DTF + 0x252c)
sym_run run_2560 := run zesuImage cutPcs 300 addr% DTF + 0x2560 (stateAt addr% DTF + 0x2560)
sym_run run_2644 := run zesuImage cutPcs 300 addr% DTF + 0x2644 (stateAt addr% DTF + 0x2644)
sym_run run_26a8 := run zesuImage cutPcs 300 addr% DTF + 0x26a8 (stateAt addr% DTF + 0x26a8)
sym_run run_275c := run zesuImage cutPcs 300 addr% DTF + 0x275c (stateAt addr% DTF + 0x275c)
sym_run run_2788 := run zesuImage cutPcs 300 addr% DTF + 0x2788 (stateAt addr% DTF + 0x2788)
sym_run run_27f0 := run zesuImage cutPcs 300 addr% DTF + 0x27f0 (stateAt addr% DTF + 0x27f0)
sym_run run_28ac := run zesuImage cutPcs 300 addr% DTF + 0x28ac (stateAt addr% DTF + 0x28ac)
sym_run run_28b0 := run zesuImage cutPcs 300 addr% DTF + 0x28b0 (stateAt addr% DTF + 0x28b0)
sym_run run_28b8 := run zesuImage cutPcs 300 addr% DTF + 0x28b8 (stateAt addr% DTF + 0x28b8)
sym_run run_29c0 := run zesuImage cutPcs 300 addr% DTF + 0x29c0 (stateAt addr% DTF + 0x29c0)
sym_run run_29d4 := run zesuImage cutPcs 300 addr% DTF + 0x29d4 (stateAt addr% DTF + 0x29d4)
sym_run run_2a08 := run zesuImage cutPcs 300 addr% DTF + 0x2a08 (stateAt addr% DTF + 0x2a08)
sym_run run_2a48 := run zesuImage cutPcs 300 addr% DTF + 0x2a48 (stateAt addr% DTF + 0x2a48)
sym_run run_2a84 := run zesuImage cutPcs 300 addr% DTF + 0x2a84 (stateAt addr% DTF + 0x2a84)
sym_run run_2ae4 := run zesuImage cutPcs 300 addr% DTF + 0x2ae4 (stateAt addr% DTF + 0x2ae4)
sym_run run_2b58 := run zesuImage cutPcs 300 addr% DTF + 0x2b58 (stateAt addr% DTF + 0x2b58)
sym_run run_2bc8 := run zesuImage cutPcs 300 addr% DTF + 0x2bc8 (stateAt addr% DTF + 0x2bc8)

end ZesuExec.Fn.DTF
