import ZesuExec.Fn.MergeInPlace.C10916.Cfg
import ZesuExec.Fn.MergeInPlace.Spill
import ZesuExec.Image.Names

/-!
# `sort.block.mergeInPlace__anon_10916` (`R10916+0x0`, 598 instructions, 8 loops): cut points and runs

Elements are `u256`, compared inline as four `u64` limbs from the top (no comparison loop). The
frame (0x110 bytes) and the inlined rotation (three reversals of 32-byte swaps that spill to the
frame) are laid out as in `__anon_11564`; the searches keep `A[0]`'s limbs in `t3`, `a1`, `a2`,
`a3`.

Cut points: the map's loop heads and joins (`R10916+0x70` is left out: its two instructions run in
the leaves of `binaryLast`'s latch), plus the loads whose address has two index terms (each
search's probe `items + 32·curr + 32·half`, the state `SP` at `t1`) or a computed base (`A[0]`,
`SP` at `a3`).
-/

namespace ZesuExec.Fn.MergeInPlace.C10916
open ZesuExec ZesuExec.Sym

def entry : Nat := addr% R10916
/-- outer loop head -/
def cOut : Nat := addr% R10916 + 0x7c
/-- `binaryFirst`: `A[0]`'s load, the loop head, the probe's load, the latch -/
def cFv : Nat := addr% R10916 + 0x94
def cF : Nat := addr% R10916 + 0xcc
def cFp : Nat := addr% R10916 + 0xe0
def cFj : Nat := addr% R10916 + 0xb0
/-- the rotation: first reversal (`A`), second (`B[..mid]`), third (all) -/
def cR0 : Nat := addr% R10916 + 0x13c
def cR1 : Nat := addr% R10916 + 0x188
def cS0 : Nat := addr% R10916 + 0x398
def cS1 : Nat := addr% R10916 + 0x3e8
def cT0 : Nat := addr% R10916 + 0x5f8
def cT1 : Nat := addr% R10916 + 0x62c
/-- after the rotation -/
def cJ : Nat := addr% R10916 + 0x844
/-- `binaryLast`: `A[0]`'s load, the loop head, the probe's load, the latch -/
def cLv : Nat := addr% R10916 + 0x874
def cL : Nat := addr% R10916 + 0x8ac
def cLp : Nat := addr% R10916 + 0x8c0
def cLj : Nat := addr% R10916 + 0x890
/-- the epilogue -/
def cEp : Nat := addr% R10916 + 0x91c

def cutPcs : List Nat :=
  [entry, cOut, cFv, cF, cFp, cFj, cR0, cR1, cS0, cS1, cT0, cT1, cJ, cLv, cL, cLp, cLj, cEp]

sym_run runE := run zesuImage cutPcs 400 entry (S0 cfg)
sym_run runOut := run zesuImage cutPcs 400 cOut (SF cfg)
sym_run runFv := run zesuImage cutPcs 400 cFv (SP cfg 13 [])
sym_run runF := run zesuImage cutPcs 400 cF SN
sym_run runFp := run zesuImage cutPcs 400 cFp (SP cfg 6 [])
sym_run runFj := run zesuImage cutPcs 400 cFj SN
sym_run runR0 := run zesuImage cutPcs 400 cR0 (SF cfg)
sym_run runR1 := run zesuImage cutPcs 400 cR1 (SR3 cfg 7 28)
sym_run runS0 := run zesuImage cutPcs 400 cS0 (SF cfg)
sym_run runS1 := run zesuImage cutPcs 400 cS1 (SR3 cfg 28 29)
sym_run runT0 := run zesuImage cutPcs 400 cT0 (SF cfg)
sym_run runT1 := run zesuImage cutPcs 400 cT1 (SR3 cfg 5 6)
sym_run runJ := run zesuImage cutPcs 400 cJ (SF cfg)
sym_run runLv := run zesuImage cutPcs 400 cLv (SP cfg 13 [])
sym_run runL := run zesuImage cutPcs 400 cL SN
sym_run runLp := run zesuImage cutPcs 400 cLp (SP cfg 6 [])
sym_run runLj := run zesuImage cutPcs 400 cLj SN
sym_run runEp := run zesuImage cutPcs 400 cEp (SE cfg)

end ZesuExec.Fn.MergeInPlace.C10916
