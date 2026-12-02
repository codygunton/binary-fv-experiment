import ZesuExec.Fn.MergeInPlace.C9098.Leaves

/-!
# `sort.block.mergeInPlace__anon_9098` over any image that contains its own: `m9098_spec_of`

`R9098.reach` (`zesu_assemble`; the plan is over any image `img` with `image.Sub img`, its runs
over `image`) at the entry cut, whose assertion is `PreAt cfg img` of the entry machine, the
comparator's contract over `img` and `img.RoRange`, and whose budget is `bound` (programme plan
S38.5). `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Vc

/-- The copy meets its contract over any image `img` containing `image` whose read-only bytes lie
in `.rodata`, given the comparator's contract over `img`. -/
theorem m9098_spec_of (img : Image) [Image.RoRange img] (h : image.Sub img)
    (hae : AeLessThan.Contract img) : Contract img :=
  fun m hpc hpre => R9098.reach img h (xE img) (by simp [R9098.plan, vcPlan]) m m
    ⟨rfl, hpc, hpre, hae, inferInstance⟩

end ZesuExec.Fn.MergeInPlace.C9098
