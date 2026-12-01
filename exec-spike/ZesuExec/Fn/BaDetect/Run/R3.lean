import ZesuExec.Fn.BaDetect.RunDefs

/-! Runs `run2d0` … `run468` of `Runs.lean`, part 3 of 3; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

-- (runs)
sym_run run2d0 := run zesuImage cutPcs 300 (addr% BAD + 0x275c) S2d0
sym_run run2f4 := run zesuImage cutPcs 300 (addr% BAD + 0x2780) SF
sym_run run300 := run zesuImage cutPcs 300 (addr% BAD + 0x278c) S300
sym_run run350 := run zesuImage cutPcs 300 (addr% BAD + 0x27dc) SF
sym_run run358 := run zesuImage cutPcs 300 (addr% BAD + 0x27e4) S358
sym_run run3cc := run zesuImage cutPcs 300 (addr% BAD + 0x2858) S3cc
sym_run run3f0 := run zesuImage cutPcs 300 (addr% BAD + 0x287c) SF
sym_run run3f8 := run zesuImage cutPcs 300 (addr% BAD + 0x2884) S3f8
sym_run run418 := run zesuImage cutPcs 300 (addr% BAD + 0x28a4) S418
sym_run run428 := run zesuImage cutPcs 300 (addr% BAD + 0x28b4) S428
sym_run run458 := run zesuImage cutPcs 300 (addr% BAD + 0x28e4) S458
sym_run run468 := run zesuImage cutPcs 300 (addr% BAD + 0x28f4) SF

end ZesuExec.Fn.BaDetect
