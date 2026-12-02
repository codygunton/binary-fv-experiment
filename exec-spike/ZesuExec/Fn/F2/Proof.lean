import ZesuExec.Fn.F2.Entry
import ZesuExec.Fn.F2.Loop

/-!
# F2 over its own image: `f2_spec_of`, for any image that contains `F2.image`

`F2.reach` (`zesu_assemble F2` here, over the items of `Fn/F2/Entry.lean` and
`Fn/F2/Loop.lean`; the plan is over `image`) at the entry cut, whose assertion is `PreAt image`
of the entry machine and whose budget is `bound`; then `Spec.of_sub` to any image that contains
`image` (programme plan S38.5). `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.F2
open ZesuExec ZesuExec.Vc

zesu_assemble F2

theorem f2_spec_image : Spec image entry bound (PreAt image) Post :=
  fun m hpc hpre => F2.reach cE (by simp [F2.plan, vcPlan]) m m ⟨rfl, hpc, hpre⟩

theorem f2_spec_of (img : Image) (h : image.Sub img) : Contract img :=
  Spec.of_sub h f2_spec_image fun _ hp => ⟨hp.1.of_sub h, hp.2⟩

end ZesuExec.Fn.F2
