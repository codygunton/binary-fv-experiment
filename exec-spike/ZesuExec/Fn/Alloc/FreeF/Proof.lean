import ZesuExec.Fn.Alloc.FreeF.Leaves
import ZesuExec.Fn.Alloc.FreeF.Auto

/-!
# `alt_fl_alloc.free` over its own image: `FreeF.freef_spec_of`

Three leaves by hand (`Leaves.lean`): the second join's two returns of an oversized block
(`leafFRet`) and the push leaf (`leafFPush`). `zesu_auto FreeF` (a query on `Leaves.lean` with
`Vc/LeafCheck`, `zmap autoleaves FreeF`, programme plan S38.2) closes the other 29 leaves by
`leaf_check` (programme plan S25), the generated `Auto<k>.lean`: the 26 entry leaves of the
size-class search, the first join's leaf and the second join's two leaves to the push.
`zesu_assemble FreeF` takes the 4 cut theorems (`Vc.lean`) and 32 leaf theorems and gives
`FreeF.reach` on `FreeF.image`; `Spec.of_sub` moves it to any image that contains `FreeF.image`
(programme plan S38.5). `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.Alloc
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc ZesuExec.Fn.Alloc.FreeF

zesu_assemble FreeF

theorem FreeF.freef_spec_image (L : List (Word × Nat)) :
    Spec FreeF.image freeEntry FreeF.bound (FreePre L) (FreePost L) := fun m hpc hpre =>
  FreeF.reach fE (by simp [FreeF.plan, freePlan]) ⟨L, m⟩ m (fFE_iff.mpr ⟨rfl, hpc, hpre⟩)

theorem FreeF.freef_spec_of (img : Image) (h : FreeF.image.Sub img) : FreeF.Contract img :=
  fun L => Spec.of_sub h (FreeF.freef_spec_image L) fun _ hp => hp

end ZesuExec.Fn.Alloc
