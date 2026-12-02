import ZesuExec.Fn.Alloc.FreeF.Proof
import ZesuExec.Image.All
import ZesuExec.Sail.Run

/-!
# `alt_fl_alloc.free` at the global image: `FreeF.freef_spec`, `FreeF.freef_sail`

The end theorems under their names and statements since S13: `FreeF.freef_spec_of` at
`zesuImage` (`FreeF.image_sub`, `Image/All.lean`); `sail_reaches` lifts it to the Sail model.
`FreeF.pre_nonvacuous` and `FreeF.post_snapshot` are in `Fn/Alloc/NonVacuous.lean`.
-/

namespace ZesuExec.Fn.Alloc
open ZesuExec ZesuExec.SailLink

theorem FreeF.freef_spec (L : List (Word × Nat)) :
    Spec zesuImage freeEntry 42 (FreePre L) (FreePost L) :=
  FreeF.freef_spec_of zesuImage FreeF.image_sub L

theorem FreeF.freef_sail (L : List (Word × Nat)) {m : Machine} {s : BinaryFv.RiscV.State}
    (h : Rel zesuImage m s) (hpc : m.pc.toNat = freeEntry) (hpre : FreePre L m) :
    SailReaches zesuImage 42 (fun s' => ∃ m', Rel zesuImage m' s' ∧ FreePost L m m') s :=
  sail_reaches h (FreeF.freef_spec L m hpc hpre)

end ZesuExec.Fn.Alloc
