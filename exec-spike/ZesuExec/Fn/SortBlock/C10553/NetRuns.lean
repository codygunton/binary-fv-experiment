import ZesuExec.Fn.SortBlock.C10553.Runs
import ZesuExec.Fn.SortBlock.NetCuts
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553`: runs of the sorting-network loop (programme plan S28)

`netStops` is the map's cut points (`cutPcs`) and six more: the jump-table load `B10553+0x314`
(state `ST`: the table word a region) and the five network entries it jumps to (`B10553+0x328`
n = 4, `B10553+0x48c` n = 5, `B10553+0x3c4` n = 6, `B10553+0x434` n = 7, `B10553+0x36c` n = 8). A run
from a call return or a join starts in `SF` (the frame), a run from a swap loop in `SWd cfg lo
off dd` (`lo` the loop register, `off` its offset from the first byte exchanged, `dd` the
elements' distance).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

/-- The jump-table load and the five network entries. -/
def netExtra : List Nat := [addr% B10553 + 0x314, addr% B10553 + 0x328, addr% B10553 + 0x48c, addr% B10553 + 0x3c4, addr% B10553 + 0x434, addr% B10553 + 0x36c]

def netStops : List Nat := cutPcs ++ netExtra

/-! ## The loop -/

sym_run runL := run zesuImage netStops 400 addr% B10553 + 0x2c8 (SF cfg)
sym_run runT := run zesuImage netStops 400 addr% B10553 + 0x314 (ST cfg)
sym_run runA4 := run zesuImage netStops 400 addr% B10553 + 0x328 (SF cfg)
sym_run runA5 := run zesuImage netStops 400 addr% B10553 + 0x48c (SF cfg)
sym_run runA6 := run zesuImage netStops 400 addr% B10553 + 0x3c4 (SF cfg)
sym_run runA7 := run zesuImage netStops 400 addr% B10553 + 0x434 (SF cfg)
sym_run runA8 := run zesuImage netStops 400 addr% B10553 + 0x36c (SF cfg)
sym_run runB := run zesuImage netStops 400 addr% B10553 + 0x288 (SF cfg)

/-! ## Network of 4 -/

sym_run run8007720c := run zesuImage netStops 400 addr% B10553 + 0x33c (SF cfg)
sym_run run80077218 := run zesuImage netStops 400 addr% B10553 + 0x348 (SWd cfg 10 0 1)
sym_run run80077e1c := run zesuImage netStops 400 addr% B10553 + 0xf4c (SF cfg)
sym_run run80077e3c := run zesuImage netStops 400 addr% B10553 + 0xf6c (SWd cfg 11 104 1)
sym_run run80077e6c := run zesuImage netStops 400 addr% B10553 + 0xf9c (SF cfg)
sym_run run80077f48 := run zesuImage netStops 400 addr% B10553 + 0x1078 (SF cfg)
sym_run run80077f50 := run zesuImage netStops 400 addr% B10553 + 0x1080 (SWd cfg 19 0 2)
sym_run run80077f7c := run zesuImage netStops 400 addr% B10553 + 0x10ac (SF cfg)
sym_run run80077fa4 := run zesuImage netStops 400 addr% B10553 + 0x10d4 (SWd cfg 11 208 2)
sym_run run80077fd0 := run zesuImage netStops 400 addr% B10553 + 0x1100 (SF cfg)
sym_run run80078004 := run zesuImage netStops 400 addr% B10553 + 0x1134 (SWd cfg 22 104 1)
sym_run run800781ac := run zesuImage netStops 400 addr% B10553 + 0x12dc (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
