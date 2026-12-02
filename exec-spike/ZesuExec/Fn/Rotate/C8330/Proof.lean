import ZesuExec.Fn.Rotate.C8330.Leaves
import ZesuExec.Fn.Rotate.C8330.Auto

/-!
# `mem.rotate__anon_8330` over its own image: `r8330_spec_of`

`R8330.reach` (`zesu_assemble R8330` here: the items of `Leaves.lean` and the generated
`Auto<k>.lean`; the plan is over `image`) at the entry cut, whose assertion is `PreAt cfg image`
of the entry machine and whose budget is `bound`; then `Spec.of_sub` to any image that contains
`image` (programme plan S38.4). `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.Rotate.C8330
open ZesuExec ZesuExec.Vc ZesuExec.Fn.Rotate

zesu_assemble R8330

theorem r8330_spec_image : Spec image entry bound (PreAt cfg image) (Post cfg) :=
  fun m hpc hpre =>
    R8330.reach cE (by simp [R8330.plan, vcPlan]) m m (fE_iff.mpr ⟨rfl, hpc, hpre⟩)

theorem r8330_spec_of (img : Image) (h : image.Sub img) : Contract img :=
  Spec.of_sub h r8330_spec_image fun _ hp => ⟨hp.1.of_sub h, hp.2⟩

end ZesuExec.Fn.Rotate.C8330
