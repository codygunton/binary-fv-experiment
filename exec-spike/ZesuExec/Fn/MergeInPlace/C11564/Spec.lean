import ZesuExec.Fn.MergeInPlace.C11564.Addr
import ZesuExec.Fn.MergeInPlace.Slice

/-!
# `sort.block.mergeInPlace__anon_11564` (`R11564+0x0`): the copy's `Cfg` and its contract over any image

A 0x110-byte frame saving `ra`, `s0`…`s11` at 0x108 … 0xa8 (no kept registers: the body uses
`s1`…`s11` as scratch). Elements are 32 bytes whose first 16 are a byte slice; the key is the
string it points to (`sliceKey`), and `pre` asks every input element's string to be present,
readable and disjoint from the items and the frame (`SlicePre`). `Contract img`: `Spec` over the
image `img` from `PreAt cfg img` to `Post cfg` (programme plan S38.5); `Final.lean` states it at
`zesuImage`.
-/

namespace ZesuExec.Fn.MergeInPlace.C11564
open ZesuExec ZesuExec.Fn.MergeInPlace

def cfg : Cfg where
  entry := addr% R11564
  fs := 0x110
  saved := [(0xa8, 27), (0xb0, 26), (0xb8, 25), (0xc0, 24), (0xc8, 23), (0xd0, 22), (0xd8, 21),
    (0xe0, 20), (0xe8, 19), (0xf0, 18), (0xf8, 9), (0x100, 8), (0x108, 1)]
  kept := []
  key := sliceKey
  pre := SlicePre 0x110

def entry : Nat := addr% R11564

def bound : Nat := 2 ^ 100

/-- The copy's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt cfg img) (Post cfg)

end ZesuExec.Fn.MergeInPlace.C11564
