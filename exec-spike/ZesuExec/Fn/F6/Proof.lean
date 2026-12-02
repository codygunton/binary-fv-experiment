import ZesuExec.Fn.F6.Cuts
import ZesuExec.Fn.F6.LeavesEntry
import ZesuExec.Fn.F6.LeavesSkip
import ZesuExec.Fn.F6.LeavesInt
import ZesuExec.Fn.F6.LeavesOpt

/-!
# F6 over any image that contains its own: `f6_spec_of`

From `F6.reach` (`zesu_assemble F6` here, over the items of `Fn/F6/Cuts.lean` and
`Fn/F6/Leaves*.lean`; `F6.plan img` over any image `img` with `image.Sub img`, its runs over
`image`) at the entry cut, whose assertion is `PreAt img` of the entry machine and whose budget is
2178: F6's `Contract img`, given decodeItem's and nextUint64's contracts over `img` and
`Image.RoRange img`. `Final.lean` takes it to `zesuImage`.
-/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Vc

zesu_assemble F6

/-- F6 meets its contract over any image `img` containing `image` whose read-only bytes lie in
`.rodata`, given decodeItem's and nextUint64's contracts over `img`. -/
theorem f6_spec_of (img : Image) [Image.RoRange img] (h : image.Sub img)
    (hF2 : F2.Contract img) (hF3 : F3.Contract img) : Contract img :=
  fun m hpc hpre => F6.reach img h cE (by simp [F6.plan, vcPlan])
    ⟨m, hF2, hF3, inferInstance, h⟩ m ⟨rfl, hpc, hpre⟩

end ZesuExec.Fn.F6
