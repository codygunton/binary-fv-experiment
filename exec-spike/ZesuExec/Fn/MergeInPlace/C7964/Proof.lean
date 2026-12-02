import ZesuExec.Fn.MergeInPlace.C7964.Leaves

/-!
# `sort.block.mergeInPlace__anon_7964` over its own image: `m7964_spec_of`

`R7964.reach` (`zesu_assemble`; the plan is over `image`) at the entry cut, whose assertion is
`PreAt cfg image` of the entry machine and whose budget is `bound`; then `Spec.of_sub` to any
image that contains `image` (programme plan S38.5). `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.MergeInPlace.C7964
open ZesuExec ZesuExec.Vc ZesuExec.Fn.MergeInPlace

theorem m7964_spec_image : Spec image entry bound (PreAt cfg image) (Post cfg) :=
  fun m hpc hpre => R7964.reach xE (by simp [R7964.plan, vcPlan]) m m ⟨rfl, hpc, hpre⟩

theorem m7964_spec_of (img : Image) (h : image.Sub img) : Contract img :=
  Spec.of_sub h m7964_spec_image fun _ hp => ⟨hp.1.of_sub h, hp.2⟩

end ZesuExec.Fn.MergeInPlace.C7964
