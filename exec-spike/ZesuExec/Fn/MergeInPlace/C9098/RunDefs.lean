import ZesuExec.Fn.MergeInPlace.C9098.Spec
import ZesuExec.Fn.MergeInPlace.C9098.Image
import ZesuExec.Fn.MergeInPlace.C9098.FamCuts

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
left out: the leaves from `cLr` and the entry run through them to `cFv`. The runs are over the
copy's own `image` (`Image.lean`, programme plan S38.5); `cfg`, `entry` are in `Spec.lean`.
-/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Sym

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

end ZesuExec.Fn.MergeInPlace.C9098
