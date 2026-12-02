import ZesuExec.Fn.Interp.RunDefs

/-! Runs `runE` … `runAddH` of `Runs.lean`, part 1 of 4; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runE := run image cutPcs 200 entry S0
sym_run runDisp := run image cutPcs 200 disp SH
sym_run runEpi := run image cutPcs 200 epi SH
sym_run runAddH := run image cutPcs 200 addH SH

end ZesuExec.Fn.Interp
