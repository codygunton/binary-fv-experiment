import ZesuExec.Fn.Rotate.C12629.Addr
import ZesuExec.Fn.Rotate.Spec
import ZesuExec.Fn.Rotate.Attr

/-!
# `mem.rotate__anon_12629`: the copy and its contract over any image (programme plan S38.4)

Element size 64, a 16-byte frame saving `s0`, `ra` at 0, 8. `Contract img`: `Spec` over the image
`img` from `PreAt cfg img` to `Post cfg`; `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.Rotate.C12629
open ZesuExec ZesuExec.Fn.Rotate

def cfg : Cfg where
  entry := addr% R12629
  E := 64
  fs := 16
  saved := [(0, 8), (8, 1)]
  kept := [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def entry : Nat := addr% R12629

@[rot_simp] def bound : Nat := 2 ^ 32 + 40

/-- The copy's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt cfg img) (Post cfg)

end ZesuExec.Fn.Rotate.C12629
