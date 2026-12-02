import ZesuExec.Fn.F0.Addr
import ZesuExec.Fn.Base
import ZesuExec.Platform

/-!
# F0 `alt_fl_alloc.remap` (`F0+0x0`, 9 instructions)

The allocator's `remap` always refuses: it returns null in `a0`. It saves and restores `ra` and
`s0` in a 16-byte frame below `sp`.

The contract is stated over any image `img` (programme plan S38.4): `PreAt img` and `Post`;
`Contract img` is `Spec` over `img`. `Final.lean` states it at `zesuImage` (`Pre`, `f0_spec`).
-/

namespace ZesuExec.Fn.F0
open ZesuExec ZesuExec.Fn

def entry : Nat := addr% F0
def bound : Nat := 9

def PreAt (img : Image) (m : Machine) : Prop := RodataLoaded img m ∧ StackOk m 16 ∧ RetAligned m

def Post (m m' : Machine) : Prop :=
  Returns m m' ∧ m'.reg 10 = 0 ∧ SameOutside (InRange (m.reg 2 - 16) 16) m m'

/-- F0's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt img) Post

end ZesuExec.Fn.F0
