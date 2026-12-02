import ZesuExec.Fn.Alloc.FreeLeaves
import ZesuExec.Fn.Alloc.Auto
import ZesuExec.Sail.Run
import ZesuExec.Image.Names

/-!
# `FreeF.freef_spec`: `alt_fl_alloc.free` meets its contract over the free-list invariant

Three leaves by hand (`FreeLeaves.lean`): the second join's two returns of an oversized block
(`leafFRet`) and the push leaf (`leafFPush`). `zesu_auto FreeF` (a query on `FreeLeaves.lean`
with `Vc/LeafCheck`, `zmap autoleaves FreeF`, programme plan S38.2) closes the other 29 leaves by
`leaf_check` (programme plan S25), the generated `Auto<k>.lean`: the 26 entry leaves of the
size-class search, the first join's leaf and the second join's two leaves to the push.
`zesu_assemble FreeF` takes the 4 cut theorems
(`FreeVc.lean`) and 32 leaf theorems and gives `FreeF.reach` on `allocImage`; `runsIn_text`
moves the run to `zesuImage`. `FreeF.freef_sail`: the same at the Sail level.
-/

namespace ZesuExec.Fn.Alloc
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc ZesuExec.SailLink

zesu_assemble FreeF

theorem FreeF.freef_spec (L : List (Word × Nat)) :
    Spec zesuImage freeEntry 42 (FreePre L) (FreePost L) := fun m hpc hpre => by
  obtain ⟨k, m', hk, hr, hq⟩ :=
    FreeF.reach fE (by simp [FreeF.plan, freePlan]) ⟨L, m⟩ m (fFE_iff.mpr ⟨rfl, hpc, hpre⟩)
  exact ⟨k, m', hk, runsIn_text hr, hq⟩

theorem FreeF.freef_sail (L : List (Word × Nat)) {m : Machine} {s : BinaryFv.RiscV.State}
    (h : Rel zesuImage m s) (hpc : m.pc.toNat = freeEntry) (hpre : FreePre L m) :
    SailReaches zesuImage 42 (fun s' => ∃ m', Rel zesuImage m' s' ∧ FreePost L m m') s :=
  sail_reaches h (FreeF.freef_spec L m hpc hpre)

/--
info: 'ZesuExec.Fn.Alloc.FreeF.freef_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FreeF.freef_spec

end ZesuExec.Fn.Alloc
