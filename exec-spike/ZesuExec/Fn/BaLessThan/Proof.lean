import ZesuExec.Fn.BaLessThan.Leaves
import ZesuExec.Fn.BaLessThan.Snaps
import ZesuExec.Sail.Run
import ZesuExec.Fn.Rotate.Spec

/-!
# `computeHash…lessThan`: `lessthan5392_spec` and `lessthan5392_sail`

`L5392.reach` (`zesu_assemble`) at the entry cut, whose assertion is `Pre` of the entry machine
and whose budget is `bound`; `sail_reaches` lifts it to the Sail model.
-/

namespace ZesuExec.Fn.BaLessThan
open ZesuExec ZesuExec.Vc ZesuExec.SailLink ZesuExec.Sym

zesu_assemble L5392

theorem l5392_spec : Spec zesuImage entry bound Pre Post :=
  fun m hpc hpre => L5392.reach cE (by simp [L5392.plan, vcPlan]) m m ⟨rfl, hpc, hpre⟩

theorem l5392_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧ Post m m') s :=
  sail_reaches h (l5392_spec m hpc hpre)

/-! ## Contract rule (a): a machine satisfying `Pre` -/

/-- `sp = 0xa0001000`, `ra = 0x80000000`, `a0 = 0xa0002000`, `a1 = 0xa0003000`; the image's
rodata and the RAM `[0xa0000000, 0xa0010000)` present (zero), nothing else. -/
def witness : Machine where
  regs := fun i =>
    if i.val = 2 then w 0xa0001000 else if i.val = 1 then w 0x80000000
    else if i.val = 10 then w 0xa0002000 else if i.val = 11 then w 0xa0003000 else 0
  pc := w entry
  mem := fun x =>
    match zesuImage.rodataByte? x.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => if Rotate.witnessRam x.toNat then some 0 else none

theorem witness_some {base j : Nat} (h1 : 0xa0000000 ≤ base) (h2 : base + j < 0xa0010000) :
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
  have r1 : witness.reg 1 = w 0x80000000 := rfl
  have r2 : witness.reg 2 = w 0xa0001000 := rfl
  have r10 : witness.reg 10 = w 0xa0002000 := rfl
  have r11 : witness.reg 11 = w 0xa0003000 := rfl
  have hfr : frame witness = w 0xa0000f30 := by unfold frame; rw [r2]; decide
  refine ⟨fun x b h => ?_, ⟨by rw [r2]; decide, by rw [r2]; decide, by rw [r2]; decide,
    fun j hj => ?_⟩, by unfold RetAligned; rw [r1]; decide,
    ⟨by rw [r10]; decide, fun j hj => ?_⟩, ⟨by rw [r11]; decide, fun j hj => ?_⟩,
    by unfold Disjoint; rw [r10, r11]; decide, by unfold Disjoint; rw [r10, hfr]; decide,
    by unfold Disjoint; rw [r11, hfr]; decide⟩
  · have hx : x < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [witness, Nat.mod_eq_of_lt hx, h]
  · rw [r2, show w 0xa0001000 - BitVec.ofNat 64 fs = w 0xa0000f30 by decide]
    exact witness_some (by omega) (by unfold fs at hj; omega)
  · rw [r10, show w 0xa0002000 + w off = w 0xa0002050 by decide]
    exact witness_some (by omega) (by unfold klen at hj; omega)
  · rw [r11, show w 0xa0003000 + w off = w 0xa0003050 by decide]
    exact witness_some (by omega) (by unfold klen at hj; omega)

/-- Contract rule (b): `Post` holds on the Unicorn snapshots `test/snapshots/L5392` (all bytes
equal, the first difference at bytes 0–19 both ways, unsigned bytes, `b` before `a` in memory),
evaluated by `decide`. -/
theorem post_snapshot : snaps.all SnapOk = true := by decide +kernel

end ZesuExec.Fn.BaLessThan
