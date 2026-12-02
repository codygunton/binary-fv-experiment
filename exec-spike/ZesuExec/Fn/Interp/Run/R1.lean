import ZesuExec.Fn.Interp.RunDefs

/-! Runs `runE` … `runAddH` of `Runs.lean`, part 1 of 4; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

-- (runs)
sym_run runE := run zesuImage cutPcs 200 entry S0
sym_run runDisp := run zesuImage cutPcs 200 disp SH
sym_run runEpi := run zesuImage cutPcs 200 epi SH
sym_run runAddH := run zesuImage cutPcs 200 addH SH

end ZesuExec.Fn.Interp
