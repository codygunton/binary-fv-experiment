import ZesuExec.Fn.Alloc.FreeF.Addr
import ZesuExec.Fn.Base
import ZesuExec.Fn.Alloc.Spec

/-!
# `alt_fl_alloc.free` (`FreeF+0x0`): its contract over any image (programme plan S38.5)

`FreePre L` and `FreePost L` (`Fn/Alloc/Spec.lean`, over the free-list invariant) do not mention
the image; `Contract img` is `Spec` over the image `img` from `FreePre L` to `FreePost L` for every
live list `L`, with entry `freeEntry` and bound 42. `Final.lean` states it at `zesuImage`
(`FreeF.freef_spec`).
-/

namespace ZesuExec.Fn.Alloc.FreeF
open ZesuExec ZesuExec.Fn

def bound : Nat := 42

/-- `free`'s contract over the image `img`. -/
def Contract (img : Image) : Prop :=
  ∀ L : List (Word × Nat), Spec img freeEntry bound (Alloc.FreePre L) (Alloc.FreePost L)

end ZesuExec.Fn.Alloc.FreeF
