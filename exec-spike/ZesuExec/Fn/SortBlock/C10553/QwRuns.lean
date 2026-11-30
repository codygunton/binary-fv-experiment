import ZesuExec.Fn.SortBlock.C10553.NetRuns
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553`: runs of the 4-way cache branch (programme plan S28)

From the frame state `SF`, one run per cut point of the branch (`B10553+0x226c` … `B10553+0x2bc8`): the
quad loop's head, the comparator and `memcpy` returns of the three merge stages, and the heads of
the three `mergeInto` loops (outer and inner).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

sym_run runQ913c := run zesuImage netStops 400 addr% B10553 + 0x226c (SF cfg)
sym_run runQ922c := run zesuImage netStops 400 addr% B10553 + 0x235c (SF cfg)
sym_run runQ9278 := run zesuImage netStops 400 addr% B10553 + 0x23a8 (SF cfg)
sym_run runQ9298 := run zesuImage netStops 400 addr% B10553 + 0x23c8 (SF cfg)
sym_run runQ92cc := run zesuImage netStops 400 addr% B10553 + 0x23fc (SF cfg)
sym_run runQ933c := run zesuImage netStops 400 addr% B10553 + 0x246c (SF cfg)
sym_run runQ9378 := run zesuImage netStops 400 addr% B10553 + 0x24a8 (SF cfg)
sym_run runQ9388 := run zesuImage netStops 400 addr% B10553 + 0x24b8 (SF cfg)
sym_run runQ93a8 := run zesuImage netStops 400 addr% B10553 + 0x24d8 (SF cfg)
sym_run runQ93cc := run zesuImage netStops 400 addr% B10553 + 0x24fc (SF cfg)
sym_run runQ9420 := run zesuImage netStops 400 addr% B10553 + 0x2550 (SF cfg)
sym_run runQ9450 := run zesuImage netStops 400 addr% B10553 + 0x2580 (SF cfg)
sym_run runQ9484 := run zesuImage netStops 400 addr% B10553 + 0x25b4 (SF cfg)
sym_run runQ94b8 := run zesuImage netStops 400 addr% B10553 + 0x25e8 (SF cfg)
sym_run runQ94f0 := run zesuImage netStops 400 addr% B10553 + 0x2620 (SF cfg)
sym_run runQ9544 := run zesuImage netStops 400 addr% B10553 + 0x2674 (SF cfg)
sym_run runQ9598 := run zesuImage netStops 400 addr% B10553 + 0x26c8 (SF cfg)
sym_run runQ95d0 := run zesuImage netStops 400 addr% B10553 + 0x2700 (SF cfg)
sym_run runQ96a0 := run zesuImage netStops 400 addr% B10553 + 0x27d0 (SF cfg)
sym_run runQ96cc := run zesuImage netStops 400 addr% B10553 + 0x27fc (SF cfg)
sym_run runQ96dc := run zesuImage netStops 400 addr% B10553 + 0x280c (SF cfg)
sym_run runQ96fc := run zesuImage netStops 400 addr% B10553 + 0x282c (SF cfg)
sym_run runQ9724 := run zesuImage netStops 400 addr% B10553 + 0x2854 (SF cfg)
sym_run runQ97ac := run zesuImage netStops 400 addr% B10553 + 0x28dc (SF cfg)
sym_run runQ97d0 := run zesuImage netStops 400 addr% B10553 + 0x2900 (SF cfg)
sym_run runQ97fc := run zesuImage netStops 400 addr% B10553 + 0x292c (SF cfg)
sym_run runQ9868 := run zesuImage netStops 400 addr% B10553 + 0x2998 (SF cfg)
sym_run runQ98a0 := run zesuImage netStops 400 addr% B10553 + 0x29d0 (SF cfg)
sym_run runQ98dc := run zesuImage netStops 400 addr% B10553 + 0x2a0c (SF cfg)
sym_run runQ9954 := run zesuImage netStops 400 addr% B10553 + 0x2a84 (SF cfg)
sym_run runQ9998 := run zesuImage netStops 400 addr% B10553 + 0x2ac8 (SF cfg)
sym_run runQ99a8 := run zesuImage netStops 400 addr% B10553 + 0x2ad8 (SF cfg)
sym_run runQ99c8 := run zesuImage netStops 400 addr% B10553 + 0x2af8 (SF cfg)
sym_run runQ99ec := run zesuImage netStops 400 addr% B10553 + 0x2b1c (SF cfg)
sym_run runQ9a50 := run zesuImage netStops 400 addr% B10553 + 0x2b80 (SF cfg)
sym_run runQ9a6c := run zesuImage netStops 400 addr% B10553 + 0x2b9c (SF cfg)
sym_run runQ9a98 := run zesuImage netStops 400 addr% B10553 + 0x2bc8 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
