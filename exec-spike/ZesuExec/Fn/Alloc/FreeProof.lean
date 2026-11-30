import ZesuExec.Fn.Alloc.FreeLeaves
import ZesuExec.Vc.LeafCheck
import ZesuExec.Sail.Run
import ZesuExec.Image.Names

/-!
# `FreeF.freef_spec`: `alt_fl_alloc.free` meets its contract over the free-list invariant

Three leaves by hand: the second join's two returns of an oversized block (`leafFRet`) and the
push leaf (`leafFPush`). `zesu_auto FreeF` closes the other 29 leaves by `leaf_check`
(programme plan S25): the 26 entry leaves of the size-class search, the first join's leaf and
the second join's two leaves to the push. `zesu_assemble FreeF` takes the 4 cut theorems
(`FreeVc.lean`) and 32 leaf theorems and gives `FreeF.reach` on `allocImage`; `runsIn_text`
moves the run to `zesuImage`. `FreeF.freef_sail`: the same at the Sail level.
-/

namespace ZesuExec.Fn.Alloc
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc ZesuExec.SailLink

theorem FreeF.leaf_1fc_0 :
    LeafGoal FreeF.plan FreeF.plan.cuts[2]! (FreeF.plan.leaves addr% FreeF + 0x1fc)[0]! := by
  leaf_intro
  exact leafFRet (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem FreeF.leaf_1fc_3 :
    LeafGoal FreeF.plan FreeF.plan.cuts[2]! (FreeF.plan.leaves addr% FreeF + 0x1fc)[3]! := by
  leaf_intro
  exact leafFRet (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem FreeF.leaf_238_0 :
    LeafGoal FreeF.plan FreeF.plan.cuts[3]! (FreeF.plan.leaves addr% FreeF + 0x238)[0]! := by
  leaf_intro
  exact leafFPush (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 400000 in
zesu_auto FreeF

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
