import ZesuExec.Fn.BaLessThan.Leaves
import ZesuExec.Fn.BaLessThan.Snaps
import ZesuExec.Sail.Run
import ZesuExec.Fn.Rotate.Spec
import ZesuExec.Image.Names
import ZesuExec.Platform

/-!
# `computeHash…lessThan`: `lessthan5392_spec` and `lessthan5392_sail`

`L5392.reach` (`zesu_assemble`) at the entry cut, whose assertion is `Pre` of the entry machine
and whose budget is `bound`; `sail_reaches` lifts it to the Sail model.
-/

namespace ZesuExec.Fn.BaLessThan
open ZesuExec ZesuExec.Vc ZesuExec.SailLink ZesuExec.Sym

/-! The `sym_run` theorems under the names `zesu_assemble` takes (`F.run_<off>`), so the kernel
compares each run equation's arguments instead of re-evaluating every run in `F.reach_from`. -/
theorem L5392.run_0 : run zesuImage cutPcs 400 entry S0 = some runE_leaves := runE
theorem L5392.run_158 : run zesuImage cutPcs 400 (pcB 2) SF = some runB2_leaves := runB2
theorem L5392.run_178 : run zesuImage cutPcs 400 (pcB 3) SF = some runB3_leaves := runB3
theorem L5392.run_194 : run zesuImage cutPcs 400 (pcB 4) SF = some runB4_leaves := runB4
theorem L5392.run_1b0 : run zesuImage cutPcs 400 (pcB 5) SF = some runB5_leaves := runB5
theorem L5392.run_1cc : run zesuImage cutPcs 400 (pcB 6) SF = some runB6_leaves := runB6
theorem L5392.run_1e8 : run zesuImage cutPcs 400 (pcB 7) SF = some runB7_leaves := runB7
theorem L5392.run_204 : run zesuImage cutPcs 400 (pcB 8) SF = some runB8_leaves := runB8
theorem L5392.run_220 : run zesuImage cutPcs 400 (pcB 9) SF = some runB9_leaves := runB9
theorem L5392.run_23c : run zesuImage cutPcs 400 (pcB 10) SF = some runB10_leaves := runB10
theorem L5392.run_258 : run zesuImage cutPcs 400 (pcB 11) SF = some runB11_leaves := runB11
theorem L5392.run_274 : run zesuImage cutPcs 400 (pcB 12) SF = some runB12_leaves := runB12
theorem L5392.run_290 : run zesuImage cutPcs 400 (pcB 13) SF = some runB13_leaves := runB13
theorem L5392.run_2b4 : run zesuImage cutPcs 400 (pcB 14) SF = some runB14_leaves := runB14
theorem L5392.run_2e0 : run zesuImage cutPcs 400 (pcB 15) SF = some runB15_leaves := runB15
theorem L5392.run_30c : run zesuImage cutPcs 400 (pcB 16) SF = some runB16_leaves := runB16
theorem L5392.run_338 : run zesuImage cutPcs 400 (pcB 17) SF = some runB17_leaves := runB17
theorem L5392.run_364 : run zesuImage cutPcs 400 (pcB 18) SF = some runB18_leaves := runB18
theorem L5392.run_390 : run zesuImage cutPcs 400 (pcB 19) SF = some runB19_leaves := runB19
theorem L5392.run_3a0 : run zesuImage cutPcs 400 epi SE = some runEp_leaves := runEp

zesu_assemble L5392

theorem l5392_spec : Spec zesuImage entry bound Pre Post :=
  fun m hpc hpre => L5392.reach cE (by simp [L5392.plan, vcPlan]) m m ⟨rfl, hpc, hpre⟩

theorem l5392_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧ Post m m') s :=
  sail_reaches h (l5392_spec m hpc hpre)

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
  have hfr : frame witness = w plat% ramAddr + 0xf30 := by unfold frame; rw [r2]; decide
  refine ⟨fun x b h => ?_, ⟨by rw [r2]; decide, by rw [r2]; decide, by rw [r2]; decide,
    fun j hj => ?_⟩, by unfold RetAligned; rw [r1]; decide,
    ⟨by rw [r10]; decide, fun j hj => ?_⟩, ⟨by rw [r11]; decide, fun j hj => ?_⟩,
    by unfold Disjoint; rw [r10, r11]; decide, by unfold Disjoint; rw [r10, hfr]; decide,
    by unfold Disjoint; rw [r11, hfr]; decide⟩
  · have hx : x < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [witness, Nat.mod_eq_of_lt hx, h]
  · rw [r2, show w plat% ramAddr + 0x1000 - BitVec.ofNat 64 fs = w plat% ramAddr + 0xf30 by decide]
    exact witness_some (by omega) (by unfold fs at hj; omega)
  · rw [r10, show w plat% ramAddr + 0x2000 + w off = w plat% ramAddr + 0x2050 by decide]
    exact witness_some (by omega) (by unfold klen at hj; omega)
  · rw [r11, show w plat% ramAddr + 0x3000 + w off = w plat% ramAddr + 0x3050 by decide]
    exact witness_some (by omega) (by unfold klen at hj; omega)

/-- Contract rule (b): `Post` holds on the Unicorn snapshots `test/snapshots/L5392` (all bytes
equal, the first difference at bytes 0–19 both ways, unsigned bytes, `b` before `a` in memory),
evaluated by `decide`. -/
theorem post_snapshot : snaps.all SnapOk = true := by decide +kernel

end ZesuExec.Fn.BaLessThan
