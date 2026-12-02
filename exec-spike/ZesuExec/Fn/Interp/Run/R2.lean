import ZesuExec.Fn.Interp.RunDefs

/-! Runs `runAddB` … `runPush1B` of `Runs.lean`, part 2 of 4; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runAddB := run image cutPcs 200 addB SAddB
sym_run runAddD := run image cutPcs 200 addD SH
sym_run runPush1H := run image cutPcs 200 push1H SH
sym_run runPush1B := run image cutPcs 200 push1B SPushB

end ZesuExec.Fn.Interp
