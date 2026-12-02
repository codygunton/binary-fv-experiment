import ZesuExec.Fn.Memmove.Run
import ZesuExec.Image.All

/-!
# `memmove` at the global image (programme plan S38.5)

`memmove_spec`, the end theorem at `zesuImage` under its name and statement since S14:
`spec_of_fetch` with the three words read from `zesuImage` by kernel `decide`. Not
`memmove_spec_of zesuImage image_sub`: `Image.Sub.of_check` depends on `Classical.choice`, and
`memmove_spec`'s axiom list (`propext`, `Quot.sound`) stays as it was.
-/

namespace ZesuExec.Fn.Memmove
open ZesuExec

theorem memmove_spec : Spec zesuImage entry bound MemcpyPre MemcpyPost :=
  spec_of_fetch (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ZesuExec.Fn.Memmove
