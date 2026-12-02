import ZesuExec.Fn.Interp.RunDefs

/-! Runs `runMloadM` … `runMloadD` of `Runs.lean`, part 4 of 4; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runMloadM := run image cutPcs 200 mloadM SMloadM
sym_run runMloadD := run image cutPcs 200 mloadD SH

end ZesuExec.Fn.Interp
