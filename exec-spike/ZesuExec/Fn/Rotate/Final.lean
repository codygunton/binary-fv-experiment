import ZesuExec.Fn.Rotate.Spec
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# `std.mem.rotate` copies at the global image (programme plan S38.4)

`Pre`, the precondition of the copies' end theorems at `zesuImage` (`PreAt c zesuImage`, written
out: the statements keep their form since S16), and the non-vacuity witness.
-/

namespace ZesuExec.Fn.Rotate
open ZesuExec ZesuExec.Sym

section
variable (c : Cfg)

def Pre (m : Machine) : Prop :=
  RodataLoaded zesuImage m ∧ StackOk m c.fs ∧ RetAligned m ∧ amt m ≤ len m ∧
  Machine.writable (ptr m).toNat (c.E * len m) = true ∧
  (∀ j < c.E * len m, (m.mem (ptr m + BitVec.ofNat 64 j)).isSome) ∧
  Disjoint (ptr m, c.E * len m) (frame c m, c.fs)

end

theorem pre_iff {c : Cfg} {m : Machine} : Pre c m ↔ PreAt c zesuImage m := Iff.rfl

/-! ## Non-vacuity: a machine satisfying `Pre` -/
/-- `sp = ramAddr+0x1000`, `ra = romAddr+0x0`, a slice of `n` elements at `ramAddr+0x2000`, `amount = a`;
the image's rodata and the witness RAM present (zero), nothing else. -/
def witness (c : Cfg) (n a : Nat) : Machine where
  regs := fun i =>
    if i.val = 2 then BitVec.ofNat 64 plat% ramAddr + 0x1000 else if i.val = 1 then BitVec.ofNat 64 plat% romAddr
    else if i.val = 10 then BitVec.ofNat 64 plat% ramAddr + 0x2000 else if i.val = 11 then BitVec.ofNat 64 n
    else if i.val = 12 then BitVec.ofNat 64 a else 0
  pc := BitVec.ofNat 64 c.entry
  mem := fun x =>
    match zesuImage.rodataByte? x.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => if witnessRam x.toNat then some 0 else none

theorem witness_present (c : Cfg) (n a : Nat) {x : Word} (h : witnessRam x.toNat = true) :
    ((witness c n a).mem x).isSome := by
  have hlo : plat% ramAddr ≤ x.toNat := by simp [witnessRam] at h; omega
  have hro : zesuImage.rodataByte? x.toNat = none := by
    cases h' : zesuImage.rodataByte? x.toNat with
    | none => rfl
    | some b => have := zesu_rodata_range h'; unfold Layout.rodataHi at this; omega
  simp only [witness, hro, h, if_true, Option.isSome_some]

/-- `Pre` holds of the witness for a slice of `n ≤ 2` elements (`E ≤ 0x4000`), `a ≤ n`, and any
copy whose frame is at most 4 KiB. -/
theorem pre_witness (c : Cfg) {n a : Nat} (hn : n ≤ 2) (ha : a ≤ n) (hfs : c.fs ≤ 0x1000)
    (hE : c.E ≤ 0x4000) : Pre c (witness c n a) := by
  have r1 : (witness c n a).reg 1 = BitVec.ofNat 64 plat% romAddr := rfl
  have r2 : (witness c n a).reg 2 = BitVec.ofNat 64 plat% ramAddr + 0x1000 := rfl
  have r10 : (witness c n a).reg 10 = BitVec.ofNat 64 plat% ramAddr + 0x2000 := rfl
  have r11' : (witness c n a).reg 11 = BitVec.ofNat 64 n := rfl
  have r12' : (witness c n a).reg 12 = BitVec.ofNat 64 a := rfl
  have r11 : len (witness c n a) = n := by unfold len; rw [r11']; simp; omega
  have r12 : amt (witness c n a) = a := by unfold amt; rw [r12']; simp; omega
  have hEn : c.E * n ≤ 0x8000 := by
    have := Nat.mul_le_mul hE hn; omega
  have hfs16 := c.fs_align
  have hsp : (BitVec.ofNat 64 plat% ramAddr + 0x1000 : Word).toNat = plat% ramAddr + 0x1000 := rfl
  have hp : (BitVec.ofNat 64 plat% ramAddr + 0x2000 : Word).toNat = plat% ramAddr + 0x2000 := rfl
  have hfr : (BitVec.ofNat 64 plat% ramAddr + 0x1000 - BitVec.ofNat 64 c.fs : Word).toNat = plat% ramAddr + 0x1000 - c.fs := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsp, BitVec.toNat_ofNat]; omega), hsp,
      BitVec.toNat_ofNat]; omega
  refine ⟨fun x b h => ?_, ⟨by rw [r2, hsp], by rw [r2, hsp]; unfold Layout.ramLo; omega,
    by rw [r2, hsp]; decide, fun j hj => witness_present c n a ?_⟩, ?_,
    by rw [r11, r12]; exact ha, ?_, fun j hj => witness_present c n a ?_, ?_⟩
  · have hx : x < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [witness, Nat.mod_eq_of_lt hx, h]
  · rw [r2]
    exact witnessRam_of (toNat_add_ofNat (by rw [hfr]; omega)) (by rw [hfr]; omega)
      (by rw [hfr]; omega)
  · unfold RetAligned; rw [r1]; decide
  · rw [r11]; simp only [ptr, r10, hp, Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi]
    simp; omega
  · rw [r11] at hj
    simp only [ptr, r10]
    exact witnessRam_of (toNat_add_ofNat (by rw [hp]; omega)) (by rw [hp]; omega) (by rw [hp]; omega)
  · rw [r11]
    unfold Disjoint frame
    simp only [ptr, r10, r2, hp, hfr]
    omega


end ZesuExec.Fn.Rotate
