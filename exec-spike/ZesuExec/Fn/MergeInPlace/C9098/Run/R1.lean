import ZesuExec.Fn.MergeInPlace.C9098.RunDefs

/-! Runs `runE` … `runFr` of `Runs.lean`, part 1 of 3; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runE := run zesuImage cutPcs 400 entry (S0 cfg)
sym_run runFv := run zesuImage cutPcs 400 cFv (SP cfg 11)
sym_run runF := run zesuImage cutPcs 400 cF SN
sym_run runFr := run zesuImage cutPcs 400 cFr (SF cfg)

end ZesuExec.Fn.MergeInPlace.C9098
