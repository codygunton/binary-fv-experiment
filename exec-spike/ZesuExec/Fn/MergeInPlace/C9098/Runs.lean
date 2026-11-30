import ZesuExec.Fn.MergeInPlace.C9098.Cfg
import ZesuExec.Fn.MergeInPlace.C9098.FamCuts
import ZesuExec.Image.Names

/-!
# `sort.block.mergeInPlace__anon_9098` (`R9098+0x0`, 435 instructions, 6 loops): runs

Elements are 24-byte `SortEntry` values; the searches call the comparator
`main.buildAccessedEntries__struct_5732.lt` (`Ae+0x0`) with the probe and a copy of `A[0]`
in the frame (`0x58` for `binaryFirst`, `0x70` for `binaryLast`). The rotation's swap loops
use `ra` and `s1`…`s11` as scratch; `items`, `B.end`, `items + 11`, `items - 12` live in frame
slots `0x08`, `0x00`, `0x18`, `0x10` and are reloaded after the rotation.

Cut points: the entry; each search's value load (`cFv`, `cLv`: the address `items + 24·as` is
the element region), loop head (`cF`, `cL`) and the comparator's return (`cFr`, `cLr`); the three
swap loops (`cR1`, `cS1`, `cT1`) and the joins after the second (`cJ0`) and third (`cJ`)
reversal; the epilogue. The map's cuts `R9098+0x74` and `R9098+0x80` (the outer loop head) are
left out: the leaves from `cLr` and the entry run through them to `cFv`.
-/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Sym

def entry : Nat := addr% R9098
/-- `binaryFirst`: the value `A[0]` (at `a1`) copied to the frame -/
def cFv : Nat := addr% R9098 + 0x94
/-- `binaryFirst`: loop head (the call) and the comparator's return -/
def cF : Nat := addr% R9098 + 0xbc
def cFr : Nat := addr% R9098 + 0xec
/-- the rotation: the swap loops of the three reversals and the joins after the last two -/
def cR1 : Nat := addr% R9098 + 0x164
def cS1 : Nat := addr% R9098 + 0x314
def cJ0 : Nat := addr% R9098 + 0x460
def cT1 : Nat := addr% R9098 + 0x4a0
def cJ : Nat := addr% R9098 + 0x5ec
/-- `binaryLast`: the value (at `a2`), loop head (the call), the comparator's return -/
def cLv : Nat := addr% R9098 + 0x614
def cL : Nat := addr% R9098 + 0x63c
def cLr : Nat := addr% R9098 + 0x66c
/-- the epilogue -/
def cEp : Nat := addr% R9098 + 0x690

def cutPcs : List Nat := [entry, cFv, cF, cFr, cR1, cS1, cJ0, cT1, cJ, cLv, cL, cLr, cEp]

sym_run runE := run zesuImage cutPcs 400 entry (S0 cfg)
sym_run runFv := run zesuImage cutPcs 400 cFv (SP cfg 11)
sym_run runF := run zesuImage cutPcs 400 cF SN
sym_run runFr := run zesuImage cutPcs 400 cFr (SF cfg)
sym_run runR1 := run zesuImage cutPcs 400 cR1 (SR cfg 13 14)
sym_run runS1 := run zesuImage cutPcs 400 cS1 (SR cfg 10 11)
sym_run runJ0 := run zesuImage cutPcs 400 cJ0 (SF cfg)
sym_run runT1 := run zesuImage cutPcs 400 cT1 (SR cfg 10 11)
sym_run runJ := run zesuImage cutPcs 400 cJ (SF cfg)
sym_run runLv := run zesuImage cutPcs 400 cLv (SP cfg 12)
sym_run runL := run zesuImage cutPcs 400 cL SN
sym_run runLr := run zesuImage cutPcs 400 cLr (SF cfg)
sym_run runEp := run zesuImage cutPcs 400 cEp (SE cfg)

end ZesuExec.Fn.MergeInPlace.C9098
