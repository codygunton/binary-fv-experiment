import ZesuExec.Fn.MemSwap.C9080.Snaps
import ZesuExec.Fn.MemSwap.C9080.Leaves

/-!
# `mem.swap__anon_9080` over its own image: `swap9080_spec_of`

`Swap9080.reach` (`zesu_assemble`; the plan is over `image`) at the entry cut for the case of
`PreAt image` at hand: `cE` (disjoint elements) or `cQ` (`a0 = a1`); both have budget `bound`;
then `Spec.of_sub` to any image that contains `image` (programme plan S38.4). `Final.lean` states
it at `zesuImage`.
-/

namespace ZesuExec.Fn.MemSwap.C9080
open ZesuExec ZesuExec.Vc ZesuExec.Sym

/-! The `sym_run` theorems under the names `zesu_assemble` takes (`F.run_<off>`, `_a<k>` for the
alt cut), so the kernel compares each run equation's arguments instead of re-evaluating the runs
in `F.reach_from`. The plan's stop list (its two cuts' pcs) and `cutPcs` have the same members. -/
theorem plan_stops (p : Nat) : (Swap9080.plan.cuts.map (·.pc)).contains p = cutPcs.contains p :=
  contains_eq (by decide +kernel) (by decide +kernel) p
theorem Swap9080.run_0 :
    run image (Swap9080.plan.cuts.map (·.pc)) 200 entry S0 = some runE_leaves :=
  (run_stops plan_stops _ _ _).trans runE
theorem Swap9080.run_0_a1 :
    run image (Swap9080.plan.cuts.map (·.pc)) 200 entry SQ = some runQ_leaves :=
  (run_stops plan_stops _ _ _).trans runQ

zesu_assemble Swap9080

theorem swap9080_spec_image : Spec image entry bound (PreAt image) Post := by
  intro m hpc hpre
  rcases hpre.2.2.2.2.2.1 with he | hd
  · exact Swap9080.reach cQ (by simp [Swap9080.plan, vcPlan]) m m ⟨rfl, hpc, hpre, he⟩
  · exact Swap9080.reach cE (by simp [Swap9080.plan, vcPlan]) m m ⟨rfl, hpc, hpre, hd⟩

theorem swap9080_spec_of (img : Image) (h : image.Sub img) : Contract img :=
  Spec.of_sub h swap9080_spec_image fun _ hp => ⟨hp.1.of_sub h, hp.2⟩

/-- Contract rule (b): `Post` holds on the Unicorn snapshots `test/snapshots/S9080` (adjacent
elements both ways, elements apart both ways, the same element), evaluated by `decide`. -/
theorem post_snapshot : snaps.all SnapOk = true := by decide +kernel

end ZesuExec.Fn.MemSwap.C9080
