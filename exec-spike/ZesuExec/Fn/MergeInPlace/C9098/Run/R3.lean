import ZesuExec.Fn.MergeInPlace.C9098.RunDefs

/-! Runs `runJ0` … `runEp` of `Runs.lean`, part 3 of 3; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runJ0 := run zesuImage cutPcs 400 cJ0 (SF cfg)
sym_run runT1 := run zesuImage cutPcs 400 cT1 (SR cfg 10 11)
sym_run runJ := run zesuImage cutPcs 400 cJ (SF cfg)
sym_run runLv := run zesuImage cutPcs 400 cLv (SP cfg 12)
sym_run runL := run zesuImage cutPcs 400 cL SN
sym_run runLr := run zesuImage cutPcs 400 cLr (SF cfg)
sym_run runEp := run zesuImage cutPcs 400 cEp (SE cfg)

end ZesuExec.Fn.MergeInPlace.C9098
