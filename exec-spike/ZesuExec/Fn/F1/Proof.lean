import ZesuExec.Fn.F1.Vc
import ZesuExec.Fn.F1.Auto

/-!
# F1 over any image that contains its own: `f1_spec_of`

From `F1.reach` (`zesu_assemblew F1` here: the items of `Fn/F1/Vc.lean` and the generated
`Auto<k>.lean`; `F1.plan img` over any image `img` with `image.Sub img`, its runs over `image`)
at the entry cut, whose assertion is `PreAt` of the entry machine and whose budget is `bound`:
F1's `Contract img`, for every allocator meeting `AllocContract img`, given F0's contract over
`img` and `Image.RoRange img`. `Final.lean` takes it to `zesuImage`.
-/

namespace ZesuExec.Fn.F1
open ZesuExec ZesuExec.Vc

zesu_assemblew F1

/-- F1 meets its contract (with the stronger exit `PostKeepAt`) over any image `img` containing
`image` whose read-only bytes lie in `.rodata`, given F0's contract over `img`. -/
theorem f1_spec_of (img : Image) [Image.RoRange img] (h : image.Sub img)
    (hF0 : F0.Contract img) : Contract img :=
  fun A L items m hpc hpre => F1.reach img h cE (by simp [F1.plan, vcPlan])
    ⟨A, L, items, m, hF0, inferInstance⟩ m ⟨rfl, hpc, hpre⟩

end ZesuExec.Fn.F1
