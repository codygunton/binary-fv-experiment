import ZesuExec.Fn.SortBlock.Spec
import ZesuExec.Fn.SortBlock.Ctx
import ZesuExec.Fn.BaLessThan.Final
import ZesuExec.Fn.AeLessThan.Final
import ZesuExec.Fn.Memmove.Final
import ZesuExec.Fn.Memset.Final
import ZesuExec.Fn.Rotate.C10572.Final
import ZesuExec.Fn.MemSwap.C9080.Final
import ZesuExec.Fn.Common
import ZesuExec.Image.All

/-!
# `std.sort.block.block` copies at the global image

`Pre c`: the end theorems' precondition, `PreAt c` at `zesuImage` under its name and text since
S28 (`Spec.lean`), so that the copies' statement hashes are unchanged. `imageC_sub`: the copies'
image `imageC` (`Ctx.lean`) is part of `zesuImage`; `ctx_holds`: the callees' contracts over it,
from their `*_spec_of` and their images' place in `imageC` (programme plan S38.5). The copies'
`Final.lean` discharge their end theorems' hypotheses with these.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec

section
variable (c : Cfg)

def Pre (m : Machine) : Prop :=
  RodataLoaded zesuImage m ∧ StackOk m c.stack ∧ RetAligned m ∧ c.E * len m < 2 ^ 32 ∧
  Machine.writable (ptr m).toNat (c.E * len m) = true ∧
  (∀ j < c.E * len m, (m.mem (ptr m + w j)).isSome) ∧
  Disjoint (ptr m, c.E * len m) (low c m, c.stack) ∧ ScratchOk c m ∧
  (c.keysDistinct = true → KeysDistinct c m)

end

theorem pre_iff {c : Cfg} {m : Machine} : Pre c m ↔ PreAt c zesuImage m := Iff.rfl

/-- `imageC`'s code and read-only segments are `zesuImage`'s (at their indices there). -/
theorem imageC_sub : imageC.Sub zesuImage :=
  Image.Sub.of_check (ti := [32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 38, 48,
    20, 21, 22, 15, 49]) (ri := [7, 8]) (by decide +kernel)

theorem ba_sub : BaLessThan.image.Sub imageC :=
  Image.Sub.of_check (ti := [15]) (ri := []) (by decide +kernel)

theorem ae_sub : AeLessThan.image.Sub imageC :=
  Image.Sub.of_check (ti := [16]) (ri := []) (by decide +kernel)

theorem mm_sub : Fn.Memmove.image.Sub imageC :=
  Image.Sub.of_check (ti := [17]) (ri := []) (by decide +kernel)

theorem ms_sub : Fn.Memset.image.Sub imageC :=
  Image.Sub.of_check (ti := [18, 19]) (ri := []) (by decide +kernel)

theorem rot_sub : Rotate.C10572.image.Sub imageC :=
  Image.Sub.of_check (ti := [20]) (ri := []) (by decide +kernel)

theorem swap_sub : MemSwap.C9080.image.Sub imageC :=
  Image.Sub.of_check (ti := [21]) (ri := []) (by decide +kernel)

/-- The callees' contracts over `imageC`. -/
theorem ctx_holds : Ctx :=
  ⟨BaLessThan.l5392_spec_of imageC ba_sub, AeLessThan.ae_spec_of imageC ae_sub,
    Fn.Memmove.memmove_spec_of imageC mm_sub, Fn.Memset.memset_spec_of imageC ms_sub,
    Rotate.C10572.r10572_spec_of imageC rot_sub, MemSwap.C9080.swap9080_spec_of imageC swap_sub⟩

end ZesuExec.Fn.SortBlock
