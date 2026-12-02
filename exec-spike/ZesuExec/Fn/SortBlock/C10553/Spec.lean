import ZesuExec.Fn.SortBlock.C10553.Addr
import ZesuExec.Fn.SortBlock.Spec
import ZesuExec.Fn.BaLessThan.Spec

/-!
# `sort.block.block__anon_10553` (`B10553+0x0`): the copy and its contract over any image

`bal.EncodeEntry` elements (104 bytes) ordered by their 20-byte `address` (`BaLessThan.key`). The
frame is `0x7f0 + 0xce20 = 54800` bytes; the stack the copy and its callees use is 55008 bytes
(the comparator's 208 below the frame). `Contract img`: `Spec` over the image `img` from
`PreAt cfg img` to `Post cfg` (`Fn/SortBlock/Spec.lean`); `Final.lean` states the end theorems at
`zesuImage` (programme plan S38.5).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec

def cfg : Cfg where
  entry := addr% B10553
  E := 104
  fs := 54800
  stack := 55008
  saved := [(0xd608, 1), (0xd600, 8), (0xd5f8, 9), (0xd5f0, 18), (0xd5e8, 19), (0xd5e0, 20), (0xd5d8, 21), (0xd5d0, 22), (0xd5c8, 23), (0xd5c0, 24), (0xd5b8, 25), (0xd5b0, 26), (0xd5a8, 27)]
  key := BaLessThan.key
  /- Per-copy distinct keys (`STATEMENTS.md` S28): the one caller, `BaTracker.computeHash`, builds
  the entries one per key of the address set `all_addrs` (`transition.zig:399`
  `all_addrs.keyIterator()`) and sorts them by address (`:474`). An obligation on `computeHash`.
  Not for the shared contract: other copies sort duplicates (`:432`, `:319`). -/
  keysDistinct := true

def entry : Nat := addr% B10553

def bound : Nat := 2 ^ 64

/-- The copy's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt cfg img) (Post cfg)

end ZesuExec.Fn.SortBlock.C10553
