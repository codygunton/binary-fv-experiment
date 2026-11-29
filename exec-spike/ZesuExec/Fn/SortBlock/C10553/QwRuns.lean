import ZesuExec.Fn.SortBlock.C10553.NetRuns

/-!
# `sort.block.block__anon_10553`: runs of the 4-way cache branch (programme plan S28)

From the frame state `SF`, one run per cut point of the branch (`0x8007913c` … `0x80079a98`): the
quad loop's head, the comparator and `memcpy` returns of the three merge stages, and the heads of
the three `mergeInto` loops (outer and inner).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

sym_run runQ913c := run zesuImage netStops 400 0x8007913c (SF cfg)
sym_run runQ922c := run zesuImage netStops 400 0x8007922c (SF cfg)
sym_run runQ9278 := run zesuImage netStops 400 0x80079278 (SF cfg)
sym_run runQ9298 := run zesuImage netStops 400 0x80079298 (SF cfg)
sym_run runQ92cc := run zesuImage netStops 400 0x800792cc (SF cfg)
sym_run runQ933c := run zesuImage netStops 400 0x8007933c (SF cfg)
sym_run runQ9378 := run zesuImage netStops 400 0x80079378 (SF cfg)
sym_run runQ9388 := run zesuImage netStops 400 0x80079388 (SF cfg)
sym_run runQ93a8 := run zesuImage netStops 400 0x800793a8 (SF cfg)
sym_run runQ93cc := run zesuImage netStops 400 0x800793cc (SF cfg)
sym_run runQ9420 := run zesuImage netStops 400 0x80079420 (SF cfg)
sym_run runQ9450 := run zesuImage netStops 400 0x80079450 (SF cfg)
sym_run runQ9484 := run zesuImage netStops 400 0x80079484 (SF cfg)
sym_run runQ94b8 := run zesuImage netStops 400 0x800794b8 (SF cfg)
sym_run runQ94f0 := run zesuImage netStops 400 0x800794f0 (SF cfg)
sym_run runQ9544 := run zesuImage netStops 400 0x80079544 (SF cfg)
sym_run runQ9598 := run zesuImage netStops 400 0x80079598 (SF cfg)
sym_run runQ95d0 := run zesuImage netStops 400 0x800795d0 (SF cfg)
sym_run runQ96a0 := run zesuImage netStops 400 0x800796a0 (SF cfg)
sym_run runQ96cc := run zesuImage netStops 400 0x800796cc (SF cfg)
sym_run runQ96dc := run zesuImage netStops 400 0x800796dc (SF cfg)
sym_run runQ96fc := run zesuImage netStops 400 0x800796fc (SF cfg)
sym_run runQ9724 := run zesuImage netStops 400 0x80079724 (SF cfg)
sym_run runQ97ac := run zesuImage netStops 400 0x800797ac (SF cfg)
sym_run runQ97d0 := run zesuImage netStops 400 0x800797d0 (SF cfg)
sym_run runQ97fc := run zesuImage netStops 400 0x800797fc (SF cfg)
sym_run runQ9868 := run zesuImage netStops 400 0x80079868 (SF cfg)
sym_run runQ98a0 := run zesuImage netStops 400 0x800798a0 (SF cfg)
sym_run runQ98dc := run zesuImage netStops 400 0x800798dc (SF cfg)
sym_run runQ9954 := run zesuImage netStops 400 0x80079954 (SF cfg)
sym_run runQ9998 := run zesuImage netStops 400 0x80079998 (SF cfg)
sym_run runQ99a8 := run zesuImage netStops 400 0x800799a8 (SF cfg)
sym_run runQ99c8 := run zesuImage netStops 400 0x800799c8 (SF cfg)
sym_run runQ99ec := run zesuImage netStops 400 0x800799ec (SF cfg)
sym_run runQ9a50 := run zesuImage netStops 400 0x80079a50 (SF cfg)
sym_run runQ9a6c := run zesuImage netStops 400 0x80079a6c (SF cfg)
sym_run runQ9a98 := run zesuImage netStops 400 0x80079a98 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
