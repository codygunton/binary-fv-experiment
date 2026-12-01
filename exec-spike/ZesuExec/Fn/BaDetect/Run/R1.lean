import ZesuExec.Fn.BaDetect.RunDefs

/-! Runs `runE` … `run16c` of `Runs.lean`, part 1 of 3; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

-- (runs)
sym_run runE := run zesuImage cutPcs 300 entry SE
sym_run run110 := run zesuImage cutPcs 300 (addr% BAD + 0x259c) S110
sym_run run12c := run zesuImage cutPcs 300 (addr% BAD + 0x25b8) S12c
sym_run run144 := run zesuImage cutPcs 300 (addr% BAD + 0x25d0) SF
sym_run run16c := run zesuImage cutPcs 300 (addr% BAD + 0x25f8) S16c

end ZesuExec.Fn.BaDetect
