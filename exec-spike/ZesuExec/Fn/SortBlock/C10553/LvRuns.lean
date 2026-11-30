import ZesuExec.Fn.SortBlock.C10553.NetRuns
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553`: runs of the merge levels (programme plan S28)

The level head `B10553+0x2204` (the `while (true)` of the merge levels, after `iterator.nextLevel()`)
and the level's end `B10553+0x21d0` (`nextLevel`: `decimal_step`, `numerator_step` doubled, the loop
test `decimal_step < len`), both from the frame state `SF`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

sym_run runLv := run zesuImage netStops 400 addr% B10553 + 0x2204 (SF cfg)
sym_run runLe := run zesuImage netStops 400 addr% B10553 + 0x21d0 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
