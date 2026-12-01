import ZesuExec.Fn.BaDetect.RunDefs

/-! Runs `run1a0` … `run2a4` of `Runs.lean`, part 2 of 3; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

-- (runs)
sym_run run1a0 := run zesuImage cutPcs 300 (addr% BAD + 0x262c) S1a0
sym_run run248 := run zesuImage cutPcs 300 (addr% BAD + 0x26d4) SF
sym_run run24c := run zesuImage cutPcs 300 (addr% BAD + 0x26d8) SF
sym_run run250 := run zesuImage cutPcs 300 (addr% BAD + 0x26dc) SF
sym_run run25c := run zesuImage cutPcs 300 (addr% BAD + 0x26e8) S25c
sym_run run2a4 := run zesuImage cutPcs 300 (addr% BAD + 0x2730) S2a4

end ZesuExec.Fn.BaDetect
