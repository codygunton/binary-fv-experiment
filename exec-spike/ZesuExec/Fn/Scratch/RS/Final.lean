import ZesuExec.Fn.Scratch.RS.Proof
import ZesuExec.Image.All
import ZesuExec.Sail.Run

/-!
# `scratch_arena.remap` at the global image: `RS.rs_spec`, `RS.rs_sail`

The end theorems under their names and statements since S13: `RS.rs_spec_of` at `zesuImage`
(`RS.image_sub`, `Image/All.lean`); `sail_reaches` lifts it to the Sail model.
`RS.pre_nonvacuous` and `RS.post_snapshot` are in `Fn/Scratch/NonVacuous.lean`.
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec

theorem RS.rs_spec : Spec zesuImage remapEntry 22 RemapPre RemapPost :=
  RS.rs_spec_of zesuImage RS.image_sub

theorem RS.rs_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : SailLink.Rel zesuImage m s)
    (hpc : m.pc.toNat = remapEntry) (hpre : RemapPre m) :
    SailLink.SailReaches zesuImage 22 (fun s' => ∃ m', SailLink.Rel zesuImage m' s' ∧ RemapPost m m') s :=
  SailLink.sail_reaches h (RS.rs_spec m hpc hpre)

end ZesuExec.Fn.Scratch
