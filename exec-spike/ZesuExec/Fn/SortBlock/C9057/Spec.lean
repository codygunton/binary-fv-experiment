import ZesuExec.Fn.SortBlock.C9057.Addr
import ZesuExec.Fn.SortBlock.Spec
import ZesuExec.Fn.AeLessThan.Spec

/-!
# `sort.block.block__anon_9057` (`B9057+0x0`): the copy and its contract over any image

`SortEntry` elements (24 bytes, `addr: [20]u8` at offset 4) ordered by `addr`
(`AeLessThan.key`). The frame is `0x7f0 + 0x2b40 = 0x3330` bytes; the stack the copy and its
callees use is 448 bytes more (`mergeInPlace__anon_9098`'s frame and its comparator's).
`Contract img`: `Spec` over the image `img` from `PreAt cfg img` to `Post cfg`
(`Fn/SortBlock/Spec.lean`; programme plan S38.5). The copy is not proved yet: its plan has open
items (`Plan.lean`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec

def cfg : Cfg where
  entry := addr% B9057
  E := 24
  fs := 0x3330
  stack := 0x3330 + 448
  saved := [(0x3328, 1), (0x3320, 8), (0x3318, 9), (0x3310, 18), (0x3308, 19), (0x3300, 20),
    (0x32f8, 21), (0x32f0, 22), (0x32e8, 23), (0x32e0, 24), (0x32d8, 25), (0x32d0, 26),
    (0x32c8, 27)]
  key := AeLessThan.key
  /- Per-copy distinct keys (`STATEMENTS.md` S28): the one caller, `buildAccessedEntries`
  (inlined in `executeBlockStateless`), builds one `SortEntry` per key of the hash map
  `access_log.accounts` (`main.zig:152`) plus the keys of `post_alloc` (`:259`) not already in
  it (`:262`), and sorts them by `addr` (`:308`). An obligation on `buildAccessedEntries`
  (`map/reviews.json` `obligations`, `f_800308b0`). -/
  keysDistinct := true

def entry : Nat := addr% B9057

def bound : Nat := 2 ^ 64

/-- The copy's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt cfg img) (Post cfg)

end ZesuExec.Fn.SortBlock.C9057
