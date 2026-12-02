import ZesuExec.Fn.Scratch.FS.Addr
import ZesuExec.Fn.Base
import ZesuExec.Fn.Scratch.Spec

/-!
# `scratch_arena.free` (`FS+0x0`): its contract over any image (programme plan S38.5)

`FreePre` and `FreePost` (`Fn/Scratch/Spec.lean`, beside `remap`'s, with the arena readers
`chunks`, `used`) do not mention the image; `FS.Contract img` is `Spec` over the image `img` from
`FreePre` to `FreePost`, with entry `freeEntry` and bound 16. `Final.lean` states it at
`zesuImage` (`FS.fs_spec`).
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec

def freeEntry : Nat := addr% FS

def FS.bound : Nat := 16

/-- `free`'s contract over the image `img`. -/
def FS.Contract (img : Image) : Prop := Spec img freeEntry FS.bound FreePre FreePost

end ZesuExec.Fn.Scratch
