import ZesuExec.Fn.AeLessThan.RunDefs

/-! Runs `runE` … `runB10` of `Runs.lean`, part 1 of 2; definitions in
`RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.AeLessThan
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runE := run image cutPcs 400 entry S0
sym_run runB2 := run image cutPcs 400 (pcB 2) SF
sym_run runB3 := run image cutPcs 400 (pcB 3) SF
sym_run runB4 := run image cutPcs 400 (pcB 4) SF
sym_run runB5 := run image cutPcs 400 (pcB 5) SF
sym_run runB6 := run image cutPcs 400 (pcB 6) SF
sym_run runB7 := run image cutPcs 400 (pcB 7) SF
sym_run runB8 := run image cutPcs 400 (pcB 8) SF
sym_run runB9 := run image cutPcs 400 (pcB 9) SF
sym_run runB10 := run image cutPcs 400 (pcB 10) SF

end ZesuExec.Fn.AeLessThan
