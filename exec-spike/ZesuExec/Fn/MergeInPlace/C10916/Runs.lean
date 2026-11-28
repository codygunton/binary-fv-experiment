import ZesuExec.Fn.MergeInPlace.C10916.Cfg
import ZesuExec.Fn.MergeInPlace.Spill

/-!
# `sort.block.mergeInPlace__anon_10916` (`0x8008a26c`, 598 instructions, 8 loops): cut points and runs

Elements are `u256`, compared inline as four `u64` limbs from the top (no comparison loop). The
frame (0x110 bytes) and the inlined rotation (three reversals of 32-byte swaps that spill to the
frame) are laid out as in `__anon_11564`; the searches keep `A[0]`'s limbs in `t3`, `a1`, `a2`,
`a3`.

Cut points: the map's loop heads and joins (`0x8008a2dc` is left out: its two instructions run in
the leaves of `binaryLast`'s latch), plus the loads whose address has two index terms (each
search's probe `items + 32·curr + 32·half`, the state `SP` at `t1`) or a computed base (`A[0]`,
`SP` at `a3`).
-/

namespace ZesuExec.Fn.MergeInPlace.C10916
open ZesuExec ZesuExec.Sym

def entry : Nat := 0x8008a26c
/-- outer loop head -/
def cOut : Nat := 0x8008a2e8
/-- `binaryFirst`: `A[0]`'s load, the loop head, the probe's load, the latch -/
def cFv : Nat := 0x8008a300
def cF : Nat := 0x8008a338
def cFp : Nat := 0x8008a34c
def cFj : Nat := 0x8008a31c
/-- the rotation: first reversal (`A`), second (`B[..mid]`), third (all) -/
def cR0 : Nat := 0x8008a3a8
def cR1 : Nat := 0x8008a3f4
def cS0 : Nat := 0x8008a604
def cS1 : Nat := 0x8008a654
def cT0 : Nat := 0x8008a864
def cT1 : Nat := 0x8008a898
/-- after the rotation -/
def cJ : Nat := 0x8008aab0
/-- `binaryLast`: `A[0]`'s load, the loop head, the probe's load, the latch -/
def cLv : Nat := 0x8008aae0
def cL : Nat := 0x8008ab18
def cLp : Nat := 0x8008ab2c
def cLj : Nat := 0x8008aafc
/-- the epilogue -/
def cEp : Nat := 0x8008ab88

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
