import ZesuExec.Fn.Memmove.Addr
import ZesuExec.Fn.Base

/-!
# `memmove` (`memmove+0x0`, 3 instructions): its contract over any image

`memmove` meets `memcpy`'s contract (`MemcpyPre`, `MemcpyPost`, `Logic.lean`): one `csr813`
step and a return. The contract is stated over any image `img` (programme plan S38.5):
`Contract img` is `Spec` over `img`. `Final.lean` states it at `zesuImage` (`memmove_spec`).
-/

namespace ZesuExec.Fn.Memmove
open ZesuExec

def entry : Nat := addr% memmove
def bound : Nat := 3

/-- `memmove`'s contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound MemcpyPre MemcpyPost

end ZesuExec.Fn.Memmove
