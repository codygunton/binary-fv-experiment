import ZesuExec.Fn.Interp.RunDefs

/-! Runs `runPush1D` … `runMloadR` of `Runs.lean`, part 3 of 4; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

-- (runs)
sym_run runPush1D := run zesuImage cutPcs 200 push1D SH
sym_run runMloadH := run zesuImage cutPcs 200 mloadH SH
sym_run runMloadB := run zesuImage cutPcs 200 mloadB SMloadB
sym_run runMloadR := run zesuImage cutPcs 200 mloadR SMloadR

end ZesuExec.Fn.Interp
