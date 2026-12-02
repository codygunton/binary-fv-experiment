import ZesuExec.Fn.MemSwap.C9080.Snaps
import ZesuExec.Fn.MemSwap.C9080.Leaves
import ZesuExec.Sail.Run
import ZesuExec.Fn.Rotate.Spec
import ZesuExec.Image.Names
import ZesuExec.Platform

/-!
# `mem.swap__anon_9080`: `swap9080_spec` and `swap9080_sail`

`Swap9080.reach` (`zesu_assemble`) at the entry cut for the case of `Pre` at hand: `cE`
(disjoint elements) or `cQ` (`a0 = a1`); both have budget `bound`. `sail_reaches` lifts the
result to the Sail model.
-/

namespace ZesuExec.Fn.MemSwap.C9080
open ZesuExec ZesuExec.Vc ZesuExec.SailLink ZesuExec.Sym

/-! The `sym_run` theorems under the names `zesu_assemble` takes (`F.run_<off>`, `_a<k>` for the
alt cut), so the kernel compares each run equation's arguments instead of re-evaluating the runs
in `F.reach_from`. The plan's stop list (its two cuts' pcs) and `cutPcs` have the same members. -/
theorem plan_stops (p : Nat) : (Swap9080.plan.cuts.map (·.pc)).contains p = cutPcs.contains p :=
  contains_eq (by decide +kernel) (by decide +kernel) p
theorem Swap9080.run_0 :
    run zesuImage (Swap9080.plan.cuts.map (·.pc)) 200 entry S0 = some runE_leaves :=
  (run_stops plan_stops _ _ _).trans runE
theorem Swap9080.run_0_a1 :
    run zesuImage (Swap9080.plan.cuts.map (·.pc)) 200 entry SQ = some runQ_leaves :=
  (run_stops plan_stops _ _ _).trans runQ

zesu_assemble Swap9080

theorem swap9080_spec : Spec zesuImage entry bound Pre Post := by
  intro m hpc hpre
  rcases hpre.2.2.2.2.2.1 with he | hd
  · exact Swap9080.reach cQ (by simp [Swap9080.plan, vcPlan]) m m ⟨rfl, hpc, hpre, he⟩
  · exact Swap9080.reach cE (by simp [Swap9080.plan, vcPlan]) m m ⟨rfl, hpc, hpre, hd⟩

theorem swap9080_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧ Post m m') s :=
  sail_reaches h (swap9080_spec m hpc hpre)

/-! ## Contract rule (a): a machine satisfying `Pre` -/

/-- `sp = ramAddr+0x1000`, `ra = romAddr+0x0`, `a0 = ramAddr+0x2000`, `a1 = ramAddr+0x3000`; the image's
rodata and the RAM `[ramAddr+0x0, ramAddr+0x10000)` present (zero), nothing else. -/
def witness : Machine where
  regs := fun i =>
    if i.val = 2 then w plat% ramAddr + 0x1000 else if i.val = 1 then w plat% romAddr
    else if i.val = 10 then w plat% ramAddr + 0x2000 else if i.val = 11 then w plat% ramAddr + 0x3000 else 0
  pc := w entry
  mem := fun x =>
    match zesuImage.rodataByte? x.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => if Rotate.witnessRam x.toNat then some 0 else none

theorem witness_some {base j : Nat} (h1 : plat% ramAddr ≤ base) (h2 : base + j < plat% ramAddr + 0x10000) :
    (witness.mem (w base + w j)).isSome := by
  have e : (w base + w j).toNat = base + j := by
    rw [toNat_add_ofNat (by simp; omega)]; simp; omega
  have hro : zesuImage.rodataByte? (w base + w j).toNat = none := by
    cases h' : zesuImage.rodataByte? (w base + w j).toNat with
    | none => rfl
    | some b => have := zesu_rodata_range h'; unfold Layout.rodataHi at this; omega
  have hr : Rotate.witnessRam (w base + w j).toNat = true := by
    rw [e]; simp [Rotate.witnessRam]; omega
  simp only [witness, hro, hr, if_true, Option.isSome_some]

theorem pre_nonvacuous : ∃ m, Pre m := by
  refine ⟨witness, ?_⟩
  have r1 : witness.reg 1 = w plat% romAddr := rfl
  have r2 : witness.reg 2 = w plat% ramAddr + 0x1000 := rfl
  have r10 : witness.reg 10 = w plat% ramAddr + 0x2000 := rfl
  have r11 : witness.reg 11 = w plat% ramAddr + 0x3000 := rfl
  have hfr : frame witness = w plat% ramAddr + 0xfb0 := by unfold frame; rw [r2]; decide
  refine ⟨fun x b h => ?_, ⟨by rw [r2]; decide, by rw [r2]; decide, by rw [r2]; decide,
    fun j hj => ?_⟩, by unfold RetAligned; rw [r1]; decide,
    ⟨by rw [r10]; decide, fun j hj => ?_⟩, ⟨by rw [r11]; decide, fun j hj => ?_⟩,
    .inr (by unfold Disjoint; rw [r10, r11]; decide), by unfold Disjoint; rw [r10, hfr]; decide,
    by unfold Disjoint; rw [r11, hfr]; decide⟩
  · have hx : x < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [witness, Nat.mod_eq_of_lt hx, h]
  · rw [r2, show w plat% ramAddr + 0x1000 - BitVec.ofNat 64 fs = w plat% ramAddr + 0xfb0 by decide]
    exact witness_some (by omega) (by unfold fs at hj; omega)
  · rw [r10]; exact witness_some (by omega) (by unfold E at hj; omega)
  · rw [r11]; exact witness_some (by omega) (by unfold E at hj; omega)

/-- Contract rule (b): `Post` holds on the Unicorn snapshots `test/snapshots/S9080` (adjacent
elements both ways, elements apart both ways, the same element), evaluated by `decide`. -/
theorem post_snapshot : snaps.all SnapOk = true := by decide +kernel

end ZesuExec.Fn.MemSwap.C9080
