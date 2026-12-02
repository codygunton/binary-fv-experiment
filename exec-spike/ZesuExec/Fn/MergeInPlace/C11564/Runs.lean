import ZesuExec.Fn.MergeInPlace.C11564.Spec
import ZesuExec.Fn.MergeInPlace.C11564.Image
import ZesuExec.Fn.MergeInPlace.Spill

/-!
# `sort.block.mergeInPlace__anon_11564` (`R11564+0x0`, 602 instructions, 8 loops): runs over its own image

Elements are 32 bytes whose first 16 are a byte slice (`ptr`, `len`); the order is
`std.mem.lessThan(u8, …)` on the slices (`key m x` = the bytes the slice points to). A 0x110-byte
frame saving `ra`, `s0`…`s11` at 0x108 … 0xa8; the body spills to the frame (`s0-0xb0` …
`s0-0x108`) and uses `ra` and `s1`…`s11` as scratch.

Cut points: the map's loop heads and joins, plus the loads whose address has two index terms
(each search's probe `items + 32·curr + 32·half`) or a spilled base (`items + 32·as`, the value
of `binaryFirst` and `binaryLast`). The runs are over `image` (`Image.lean`, programme plan S38.5).
-/

namespace ZesuExec.Fn.MergeInPlace.C11564
open ZesuExec ZesuExec.Sym

def cOut : Nat := addr% R11564 + 0x84
def cFv : Nat := addr% R11564 + 0x9c
def cF : Nat := addr% R11564 + 0xcc
/-- `binaryFirst`: the length comparison after an equal common prefix, and the loop latch -/
def cFn : Nat := addr% R11564 + 0xb0
def cFj : Nat := addr% R11564 + 0xc8
def cFp : Nat := addr% R11564 + 0xe4
def cFc : Nat := addr% R11564 + 0x104
def cR0 : Nat := addr% R11564 + 0x150
def cR1 : Nat := addr% R11564 + 0x19c
def cS0 : Nat := addr% R11564 + 0x3ac
def cS1 : Nat := addr% R11564 + 0x3fc
def cT0 : Nat := addr% R11564 + 0x60c
def cT1 : Nat := addr% R11564 + 0x640
def cJ : Nat := addr% R11564 + 0x858
def cLv : Nat := addr% R11564 + 0x88c
def cL : Nat := addr% R11564 + 0x8b0
/-- `binaryLast`: the length comparison and the loop latch -/
def cLn : Nat := addr% R11564 + 0x91c
def cLj : Nat := addr% R11564 + 0x8ac
def cLp : Nat := addr% R11564 + 0x8c8
def cLc : Nat := addr% R11564 + 0x8e8
def cEp : Nat := addr% R11564 + 0x92c
def cutPcs : List Nat :=
  [entry, cOut, cFv, cF, cFn, cFj, cFp, cFc, cR0, cR1, cS0, cS1, cT0, cT1, cJ, cLv, cL, cLn, cLj,
    cLp, cLc, cEp]

sym_run runE := run image cutPcs 400 entry (S0 cfg)
sym_run runOut := run image cutPcs 400 cOut (SF cfg)
sym_run runFv := run image cutPcs 400 cFv (SP cfg 11 [])
sym_run runF := run image cutPcs 400 cF SN
sym_run runFp := run image cutPcs 400 cFp (SP cfg 10 [])
sym_run runFc := run image cutPcs 400 cFc (SC 11 13)
sym_run runFn := run image cutPcs 400 cFn SN
sym_run runFj := run image cutPcs 400 cFj SN
sym_run runR0 := run image cutPcs 400 cR0 (SF cfg)
sym_run runR1 := run image cutPcs 400 cR1 (SR3 cfg 28 29)
sym_run runS0 := run image cutPcs 400 cS0 (SF cfg)
sym_run runS1 := run image cutPcs 400 cS1 (SR3 cfg 29 30)
sym_run runT0 := run image cutPcs 400 cT0 (SF cfg)
sym_run runT1 := run image cutPcs 400 cT1 (SR3 cfg 6 7)
sym_run runJ := run image cutPcs 400 cJ (SF cfg)
sym_run runLv := run image cutPcs 400 cLv (SP cfg 11 [])
sym_run runL := run image cutPcs 400 cL SN
sym_run runLp := run image cutPcs 400 cLp (SP cfg 10 [])
sym_run runLc := run image cutPcs 400 cLc (SC 13 11)
sym_run runLn := run image cutPcs 400 cLn SN
sym_run runLj := run image cutPcs 400 cLj SN
sym_run runEp := run image cutPcs 400 cEp (SE cfg)

end ZesuExec.Fn.MergeInPlace.C11564
