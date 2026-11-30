import ZesuExec.Fn.MergeInPlace.C10916.Key
import ZesuExec.Image.Names

/-!
# `sort.block.mergeInPlace__anon_10916` (`R10916+0x0`): the copy's `Cfg`

A 0x110-byte frame saving `ra`, `s0`…`s11` at 0x108 … 0xa8 (no kept registers: the inlined
rotation uses `ra` and `s1`…`s11` as scratch). Elements are `u256`, ordered as numbers
(`u256Key`: the bytes most significant first); the key needs nothing of the machine.
-/

namespace ZesuExec.Fn.MergeInPlace.C10916
open ZesuExec

def cfg : Cfg where
  entry := addr% R10916
  fs := 0x110
  saved := [(0xa8, 27), (0xb0, 26), (0xb8, 25), (0xc0, 24), (0xc8, 23), (0xd0, 22), (0xd8, 21),
    (0xe0, 20), (0xe8, 19), (0xf0, 18), (0xf8, 9), (0x100, 8), (0x108, 1)]
  kept := []
  key := fun _ => u256Key
  pre := fun _ => True

end ZesuExec.Fn.MergeInPlace.C10916
