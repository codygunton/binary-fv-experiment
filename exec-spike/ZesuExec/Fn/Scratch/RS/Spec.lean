import ZesuExec.Fn.Scratch.RS.Addr
import ZesuExec.Fn.Base
import ZesuExec.Fn.Scratch.Spec

/-!
# `scratch_arena.remap` (`RS+0x0`): its contract over any image (programme plan S38.5)

`RemapPre` and `RemapPost` (`Fn/Scratch/Spec.lean`, shared with `scratch_arena.free`) do not
mention the image; `Contract img` is `Spec` over the image `img` from `RemapPre` to `RemapPost`,
with entry `remapEntry` and bound 22. `Final.lean` states it at `zesuImage` (`RS.rs_spec`).
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec

def remapEntry : Nat := addr% RS

def RS.bound : Nat := 22

/-- `remap`'s contract over the image `img`. -/
def RS.Contract (img : Image) : Prop := Spec img remapEntry RS.bound RemapPre RemapPost

end ZesuExec.Fn.Scratch
