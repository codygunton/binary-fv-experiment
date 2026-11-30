import ZesuExec.Fn.SortBlock.C10553.NetRuns
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553`: runs of the 2-way cache branch (programme plan S28)

From the frame state `SF`: the pair loop's head `B10553+0x33e8`, the returns of its two comparisons
(`B10553+0x343c`, `B10553+0x3458`), of the rotation (`B10553+0x33b0`, also the join after a pair), of the
`memcpy` of `A` into the cache (`B10553+0x348c`), the merge loop `B10553+0x34c4` and its run of `B`
elements `B10553+0x34fc`, the returns in it (`B10553+0x3510` comparator, `B10553+0x352c` `memmove`,
`B10553+0x3550` `memcpy`), the copy of the rest (`B10553+0x3610`) and its return `B10553+0x3648`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

sym_run runPH := run zesuImage netStops 400 addr% B10553 + 0x33e8 (SF cfg)
sym_run runP30c := run zesuImage netStops 400 addr% B10553 + 0x343c (SF cfg)
sym_run runP328 := run zesuImage netStops 400 addr% B10553 + 0x3458 (SF cfg)
sym_run runP35c := run zesuImage netStops 400 addr% B10553 + 0x348c (SF cfg)
sym_run runP280 := run zesuImage netStops 400 addr% B10553 + 0x33b0 (SF cfg)
sym_run runP394 := run zesuImage netStops 400 addr% B10553 + 0x34c4 (SF cfg)
sym_run runP3cc := run zesuImage netStops 400 addr% B10553 + 0x34fc (SF cfg)
sym_run runP3e0 := run zesuImage netStops 400 addr% B10553 + 0x3510 (SF cfg)
sym_run runP3fc := run zesuImage netStops 400 addr% B10553 + 0x352c (SF cfg)
sym_run runP420 := run zesuImage netStops 400 addr% B10553 + 0x3550 (SF cfg)
sym_run runP4e0 := run zesuImage netStops 400 addr% B10553 + 0x3610 (SF cfg)
sym_run runP518 := run zesuImage netStops 400 addr% B10553 + 0x3648 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
