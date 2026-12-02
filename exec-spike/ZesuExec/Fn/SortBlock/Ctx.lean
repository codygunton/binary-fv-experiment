import ZesuExec.Fn.SortBlock.C10553.Image
import ZesuExec.Fn.SortBlock.C9057.Image
import ZesuExec.Fn.BaLessThan.Spec
import ZesuExec.Fn.BaLessThan.Image
import ZesuExec.Fn.AeLessThan.Spec
import ZesuExec.Fn.AeLessThan.Image
import ZesuExec.Fn.Memmove.Spec
import ZesuExec.Fn.Memmove.Image
import ZesuExec.Fn.Memset.Spec
import ZesuExec.Fn.Memset.Image
import ZesuExec.Fn.Rotate.C10572.Spec
import ZesuExec.Fn.Rotate.C10572.Image
import ZesuExec.Fn.MemSwap.C9080.Spec
import ZesuExec.Fn.MemSwap.C9080.Image

/-!
# `std.sort.block.block` copies: the image the plans run over and the callees' contracts

`imageC`: the two copies' own images (`C10553/Image.lean`, `C9057/Image.lean`, generated) and
those of the functions they call: `computeHash…lessThan` (`Fn/BaLessThan`),
`buildAccessedEntries…lt` (`Fn/AeLessThan`), `memmove` (`Fn/Memmove`), `memset` (`Fn/Memset`),
`mem.rotate__anon_10572` (`Fn/Rotate/C10572`) and `mem.swap__anon_9080` (`Fn/MemSwap/C9080`).
The plans `B10553` and `B9057` are over this one closed image (their runs are over it too), so
that the leaf tactics, which compute cut indices and decide cut membership on the closed plan,
apply unchanged (programme plan S38.5).

`Ctx`: the callees' contracts over `imageC` (`Contract` of each callee's `Spec.lean`). The copies'
assertions carry it (in `PreI`, `Cuts.lean`); a callee of a plan is called with it and its own
precondition over `imageC`. `Final.lean` proves it from the callees' `*_spec_of` and
`imageC.Sub zesuImage`.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec

/-- The copies' code and read-only data and those of their callees. -/
def imageC : Image where
  text := C10553.image.text ++ C9057.image.text ++ BaLessThan.image.text ++
    AeLessThan.image.text ++ Fn.Memmove.image.text ++ Fn.Memset.image.text ++
    Rotate.C10572.image.text ++ MemSwap.C9080.image.text
  rodata := C10553.image.rodata ++ C9057.image.rodata ++ BaLessThan.image.rodata ++
    AeLessThan.image.rodata ++ Fn.Memmove.image.rodata ++ Fn.Memset.image.rodata ++
    Rotate.C10572.image.rodata ++ MemSwap.C9080.image.rodata

instance : Image.RoRange imageC := .of_check imageC (by decide)

/-- The callees' contracts over `imageC`. -/
structure Ctx : Prop where
  ba : BaLessThan.Contract imageC
  ae : AeLessThan.Contract imageC
  mm : Fn.Memmove.Contract imageC
  ms : Fn.Memset.Contract imageC
  rot : Rotate.C10572.Contract imageC
  swap : MemSwap.C9080.Contract imageC

end ZesuExec.Fn.SortBlock
