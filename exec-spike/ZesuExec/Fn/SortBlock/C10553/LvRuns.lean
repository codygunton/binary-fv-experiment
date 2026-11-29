import ZesuExec.Fn.SortBlock.C10553.NetRuns

/-!
# `sort.block.block__anon_10553`: runs of the merge levels (programme plan S28)

The level head `0x800790d4` (the `while (true)` of the merge levels, after `iterator.nextLevel()`)
and the level's end `0x800790a0` (`nextLevel`: `decimal_step`, `numerator_step` doubled, the loop
test `decimal_step < len`), both from the frame state `SF`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

sym_run runLv := run zesuImage netStops 400 0x800790d4 (SF cfg)
sym_run runLe := run zesuImage netStops 400 0x800790a0 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
