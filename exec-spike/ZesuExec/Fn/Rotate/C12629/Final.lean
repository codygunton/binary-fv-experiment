import ZesuExec.Fn.Rotate.C12629.Proof
import ZesuExec.Fn.Rotate.Final
import ZesuExec.Image.All
import ZesuExec.Sail.Run

/-!
# `mem.rotate__anon_12629` at the global image: `r12629_spec`, `r12629_sail`

The end theorems under their names and statements since S16: `r12629_spec_of` at `zesuImage`
(`image_sub`, `Image/All.lean`); `sail_reaches` lifts it to the Sail model.
-/

namespace ZesuExec.Fn.Rotate.C12629
open ZesuExec ZesuExec.SailLink ZesuExec.Fn.Rotate

theorem r12629_spec : Spec zesuImage entry bound (Pre cfg) (Post cfg) :=
  r12629_spec_of zesuImage image_sub

theorem r12629_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre cfg m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧ Post cfg m m') s :=
  sail_reaches h (r12629_spec m hpc hpre)

/-- Contract rule (a): `Pre` holds of a concrete machine (two elements, rotated by one). -/
theorem pre_nonvacuous : ∃ m, Pre cfg m := ⟨_, pre_witness cfg (n := 2) (a := 1) (by decide) (by decide) (by decide) (by decide)⟩

end ZesuExec.Fn.Rotate.C12629
