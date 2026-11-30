import ZesuExec.Fn.MergeInPlace.C9098.Fam
import ZesuExec.Image.Names

/-!
# `sort.block.mergeInPlace__anon_9098` (`R9098+0x0`): the copy's `Cfg`

A 0xf0-byte frame saving `ra`, `s0`…`s11` at 0xe8 … 0x88 (no kept registers: the body uses
`ra` and `s1`…`s11` as scratch in the rotation). Elements are 24-byte `SortEntry` values ordered
by their 20-byte address field (`AeLessThan.key`: bytes `4 … 23`), which the comparator
`main.buildAccessedEntries__struct_5732.lt` compares; nothing extra is needed of the entry machine.
-/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec

def cfg : Cfg where
  entry := addr% R9098
  fs := 0xf0
  saved := [(0x88, 27), (0x90, 26), (0x98, 25), (0xa0, 24), (0xa8, 23), (0xb0, 22), (0xb8, 21),
    (0xc0, 20), (0xc8, 19), (0xd0, 18), (0xd8, 9), (0xe0, 8), (0xe8, 1)]
  kept := []
  key := fun _ => AeLessThan.key
  pre := fun _ => True

end ZesuExec.Fn.MergeInPlace.C9098
