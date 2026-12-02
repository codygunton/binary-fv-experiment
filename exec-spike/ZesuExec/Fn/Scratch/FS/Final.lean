import ZesuExec.Fn.Scratch.FS.Proof
import ZesuExec.Image.All
import ZesuExec.Sail.Run

/-!
# `scratch_arena.free` at the global image: `FS.fs_spec`, `FS.fs_sail`

The end theorems under their names and statements since S13: `FS.fs_spec_of` at `zesuImage`
(`FS.image_sub`, `Image/All.lean`); `sail_reaches` lifts it to the Sail model.
`FS.pre_nonvacuous` and `FS.post_snapshot` are in `Fn/Scratch/NonVacuous.lean`.
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec

theorem FS.fs_spec : Spec zesuImage freeEntry 16 FreePre FreePost :=
  FS.fs_spec_of zesuImage FS.image_sub

theorem FS.fs_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : SailLink.Rel zesuImage m s)
    (hpc : m.pc.toNat = freeEntry) (hpre : FreePre m) :
    SailLink.SailReaches zesuImage 16 (fun s' => ∃ m', SailLink.Rel zesuImage m' s' ∧ FreePost m m') s :=
  SailLink.sail_reaches h (FS.fs_spec m hpc hpre)

end ZesuExec.Fn.Scratch
