import ZesuExec.Fn.Alloc.AllocE
import ZesuExec.Fn.Alloc.AllocJ
import ZesuExec.Fn.Alloc.AllocLeaves

/-!
# `alt_fl_alloc.alloc` over its own image: `AllocF.allocf_spec_of`

`zesu_assemble AllocF` takes the 9 cut theorems and 43 leaf theorems and gives `AllocF.reach`
on `AllocF.image`; `Spec.of_sub` carries the run to any image that contains `AllocF.image`
(programme plan S38.4). `Final.lean` states it at `zesuImage` (`AllocF.allocf_spec`,
`AllocF.allocf_sail`). (The theorems sit in the plan's namespace, named after it, so that
`zesu-status` finds them and their `pre_nonvacuous` and `post_snapshot` beside them.)
-/

namespace ZesuExec.Fn.Alloc
open ZesuExec ZesuExec.Vc

zesu_assemble AllocF

theorem AllocF.allocf_spec_image (L : List (Word × Nat)) :
    Spec AllocF.image allocEntry 53 (AllocPre L) (AllocPost L) := fun m hpc hpre =>
  AllocF.reach cE (by simp [AllocF.plan, allocPlan]) ⟨L, m⟩ m ⟨rfl, hpc, hpre⟩

theorem AllocF.allocf_spec_of (img : Image) (h : AllocF.image.Sub img) : AllocF.Contract img :=
  fun L => Spec.of_sub h (AllocF.allocf_spec_image L) fun _ hp => hp

end ZesuExec.Fn.Alloc
