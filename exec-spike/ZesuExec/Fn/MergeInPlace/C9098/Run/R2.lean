import ZesuExec.Fn.MergeInPlace.C9098.RunDefs

/-! Runs `runR1` … `runS1` of `Runs.lean`, part 2 of 3; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runR1 := run zesuImage cutPcs 400 cR1 (SR cfg 13 14)
sym_run runS1 := run zesuImage cutPcs 400 cS1 (SR cfg 10 11)

end ZesuExec.Fn.MergeInPlace.C9098
