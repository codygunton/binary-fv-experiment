import ZesuExec.Fn.MergeInPlace.C7964.Addr
import ZesuExec.Fn.MergeInPlace.Spec

/-!
# `sort.block.mergeInPlace__anon_7964`: the copy and its contract over any image (programme plan S38.5)

Elements are `[32]u8`, ordered by `std.mem.lessThan(u8, …)` on the element itself (`key = id`).
A 0x70-byte frame saving `s4`, `s3`, `s2`, `s1`, `s0`, `ra` at 0x40 … 0x68. `Contract img`:
`Spec` over the image `img` from `PreAt cfg img` to `Post cfg`; `Final.lean` states it at
`zesuImage`.
-/

namespace ZesuExec.Fn.MergeInPlace.C7964
open ZesuExec ZesuExec.Fn.MergeInPlace

def cfg : Cfg where
  entry := addr% R7964
  fs := 0x70
  saved := [(0x40, 20), (0x48, 19), (0x50, 18), (0x58, 9), (0x60, 8), (0x68, 1)]
  kept := [21, 22, 23, 24, 25, 26, 27]
  key := fun _ x => x
  pre := fun _ => True

def entry : Nat := addr% R7964

def bound : Nat := 4611686018427387904

/-- The copy's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt cfg img) (Post cfg)

end ZesuExec.Fn.MergeInPlace.C7964
