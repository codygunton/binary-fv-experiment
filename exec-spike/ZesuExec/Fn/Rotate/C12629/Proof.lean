import ZesuExec.Fn.Rotate.C12629.Leaves

/-!
# `mem.rotate__anon_12629` over its own image: `r12629_spec_of`

`R12629.reach` (`zesu_assemble`; the plan is over `image`) at the entry cut, whose assertion is
`PreAt cfg image` of the entry machine and whose budget is `bound`; then `Spec.of_sub` to any
image that contains `image` (programme plan S38.4). `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.Rotate.C12629
open ZesuExec ZesuExec.Vc ZesuExec.Fn.Rotate

theorem r12629_spec_image : Spec image entry bound (PreAt cfg image) (Post cfg) :=
  fun m hpc hpre => R12629.reach cE (by simp [R12629.plan, vcPlan]) m m ⟨rfl, hpc, hpre⟩

theorem r12629_spec_of (img : Image) (h : image.Sub img) : Contract img :=
  Spec.of_sub h r12629_spec_image fun _ hp => ⟨hp.1.of_sub h, hp.2⟩

end ZesuExec.Fn.Rotate.C12629
