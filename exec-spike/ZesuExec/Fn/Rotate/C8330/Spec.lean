import ZesuExec.Fn.Rotate.C8330.Addr
import ZesuExec.Fn.Rotate.Spec
import ZesuExec.Fn.Rotate.Attr

/-!
# `mem.rotate__anon_8330`: the copy and its contract over any image (programme plan S38.4)

Element size 48, a 32-byte frame saving `s1`, `s0`, `ra` at 8, 16, 24. `Contract img`: `Spec` over
the image `img` from `PreAt cfg img` to `Post cfg`; `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.Rotate.C8330
open ZesuExec ZesuExec.Fn.Rotate

def cfg : Cfg where
  entry := addr% R8330
  E := 48
  fs := 32
  saved := [(8, 9), (16, 8), (24, 1)]
  kept := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def entry : Nat := addr% R8330

@[rot_simp] def bound : Nat := 2 ^ 32 + 40

/-- The copy's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt cfg img) (Post cfg)

end ZesuExec.Fn.Rotate.C8330
