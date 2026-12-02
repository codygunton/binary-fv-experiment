import ZesuExec.Fn.AeLessThan.RunDefs

/-! Runs `runB11` … `runEp` of `Runs.lean`, part 2 of 2; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.AeLessThan
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

-- (runs)
sym_run runB11 := run zesuImage cutPcs 400 (pcB 11) SF
sym_run runB12 := run zesuImage cutPcs 400 (pcB 12) SF
sym_run runB13 := run zesuImage cutPcs 400 (pcB 13) SF
sym_run runB14 := run zesuImage cutPcs 400 (pcB 14) SF
sym_run runB15 := run zesuImage cutPcs 400 (pcB 15) SF
sym_run runB16 := run zesuImage cutPcs 400 (pcB 16) SF
sym_run runB17 := run zesuImage cutPcs 400 (pcB 17) SF
sym_run runB18 := run zesuImage cutPcs 400 (pcB 18) SF
sym_run runB19 := run zesuImage cutPcs 400 (pcB 19) SF
sym_run runEp := run zesuImage cutPcs 400 epi SE

end ZesuExec.Fn.AeLessThan
