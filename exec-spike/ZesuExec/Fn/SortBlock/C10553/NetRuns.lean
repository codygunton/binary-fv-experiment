import ZesuExec.Fn.SortBlock.C10553.Runs
import ZesuExec.Fn.SortBlock.NetCuts

/-!
# `sort.block.block__anon_10553`: runs of the sorting-network loop (programme plan S28)

`netStops` is the map's cut points (`cutPcs`) and six more: the jump-table load `0x800771e4`
(state `ST`: the table word a region) and the five network entries it jumps to (`0x800771f8`
n = 4, `0x8007735c` n = 5, `0x80077294` n = 6, `0x80077304` n = 7, `0x8007723c` n = 8). A run
from a call return or a join starts in `SF` (the frame), a run from a swap loop in `SWd cfg lo
off dd` (`lo` the loop register, `off` its offset from the first byte exchanged, `dd` the
elements' distance).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

/-- The jump-table load and the five network entries. -/
def netExtra : List Nat := [0x800771e4, 0x800771f8, 0x8007735c, 0x80077294, 0x80077304, 0x8007723c]

def netStops : List Nat := cutPcs ++ netExtra

/-! ## The loop -/

sym_run runL := run zesuImage netStops 400 0x80077198 (SF cfg)
sym_run runT := run zesuImage netStops 400 0x800771e4 (ST cfg)
sym_run runA4 := run zesuImage netStops 400 0x800771f8 (SF cfg)
sym_run runA5 := run zesuImage netStops 400 0x8007735c (SF cfg)
sym_run runA6 := run zesuImage netStops 400 0x80077294 (SF cfg)
sym_run runA7 := run zesuImage netStops 400 0x80077304 (SF cfg)
sym_run runA8 := run zesuImage netStops 400 0x8007723c (SF cfg)
sym_run runB := run zesuImage netStops 400 0x80077158 (SF cfg)

/-! ## Network of 4 -/

sym_run run8007720c := run zesuImage netStops 400 0x8007720c (SF cfg)
sym_run run80077218 := run zesuImage netStops 400 0x80077218 (SWd cfg 10 0 1)
sym_run run80077e1c := run zesuImage netStops 400 0x80077e1c (SF cfg)
sym_run run80077e3c := run zesuImage netStops 400 0x80077e3c (SWd cfg 11 104 1)
sym_run run80077e6c := run zesuImage netStops 400 0x80077e6c (SF cfg)
sym_run run80077f48 := run zesuImage netStops 400 0x80077f48 (SF cfg)
sym_run run80077f50 := run zesuImage netStops 400 0x80077f50 (SWd cfg 19 0 2)
sym_run run80077f7c := run zesuImage netStops 400 0x80077f7c (SF cfg)
sym_run run80077fa4 := run zesuImage netStops 400 0x80077fa4 (SWd cfg 11 208 2)
sym_run run80077fd0 := run zesuImage netStops 400 0x80077fd0 (SF cfg)
sym_run run80078004 := run zesuImage netStops 400 0x80078004 (SWd cfg 22 104 1)
sym_run run800781ac := run zesuImage netStops 400 0x800781ac (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
