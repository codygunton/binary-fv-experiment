import ZesuExec.Fn.MergeInPlace.C10916.Addr
import ZesuExec.Fn.MergeInPlace.C10916.Key

/-!
# `sort.block.mergeInPlace__anon_10916` (`R10916+0x0`): the copy's `Cfg` and its contract over any image

A 0x110-byte frame saving `ra`, `s0`…`s11` at 0x108 … 0xa8 (no kept registers: the inlined
rotation uses `ra` and `s1`…`s11` as scratch). Elements are `u256`, ordered as numbers
(`u256Key`: the bytes most significant first); the key needs nothing of the machine.
`Contract img`: `Spec` over the image `img` from `PreAt cfg img` to `Post cfg` (programme plan
S38.5); `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.MergeInPlace.C10916
open ZesuExec ZesuExec.Fn.MergeInPlace

def cfg : Cfg where
  entry := addr% R10916
  fs := 0x110
  saved := [(0xa8, 27), (0xb0, 26), (0xb8, 25), (0xc0, 24), (0xc8, 23), (0xd0, 22), (0xd8, 21),
    (0xe0, 20), (0xe8, 19), (0xf0, 18), (0xf8, 9), (0x100, 8), (0x108, 1)]
  kept := []
  key := fun _ => u256Key
  pre := fun _ => True

def entry : Nat := addr% R10916

def bound : Nat := 2 ^ 100

/-- The copy's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt cfg img) (Post cfg)

end ZesuExec.Fn.MergeInPlace.C10916
