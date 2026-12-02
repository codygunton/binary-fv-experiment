import ZesuExec.Fn.Interp.RunDefs

/-! Runs `runAddB` … `runPush1B` of `Runs.lean`, part 2 of 4; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

-- (runs)
sym_run runAddB := run zesuImage cutPcs 200 addB SAddB
sym_run runAddD := run zesuImage cutPcs 200 addD SH
sym_run runPush1H := run zesuImage cutPcs 200 push1H SH
sym_run runPush1B := run zesuImage cutPcs 200 push1B SPushB

end ZesuExec.Fn.Interp
