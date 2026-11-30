import ZesuExec.Fn.Common
import ZesuExec.Image.Names
import ZesuExec.Platform

/-!
# F0 `alt_fl_alloc.remap` (`F0+0x0`, 9 instructions)

The allocator's `remap` always refuses: it returns null in `a0`. It saves and restores `ra` and
`s0` in a 16-byte frame below `sp`.
-/

namespace ZesuExec.Fn.F0
open ZesuExec ZesuExec.Fn

def entry : Nat := addr% F0
def bound : Nat := 9

def Pre (m : Machine) : Prop := RodataLoaded zesuImage m ∧ StackOk m 16 ∧ RetAligned m

def Post (m m' : Machine) : Prop :=
  Returns m m' ∧ m'.reg 10 = 0 ∧ SameOutside (InRange (m.reg 2 - 16) 16) m m'

/-- A machine satisfying `Pre`: `sp = ramAddr+0x1000`, the 16 bytes below it zero, `ra = romAddr+0x0`,
the image's rodata loaded. -/
def witness : Machine where
  regs := fun i => if i.val = 2 then plat% ramAddr + 0x1000 else if i.val = 1 then plat% romAddr else 0
  pc := BitVec.ofNat 64 entry
  mem := fun a =>
    match zesuImage.rodataByte? a.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => if plat% ramAddr + 0xff0 ≤ a.toNat ∧ a.toNat < plat% ramAddr + 0x1000 then some 0 else none

theorem witness_rodata : RodataLoaded zesuImage witness := by
  intro a b h
  have ha : a < 2 ^ 64 := by
    have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
  simp [witness, Nat.mod_eq_of_lt ha, h]

example : ∃ m, Pre m := by
  refine ⟨witness, witness_rodata, ⟨by decide, by decide, by decide, ?_⟩,
    by unfold RetAligned; decide⟩
  intro j hj
  have hr : witness.reg 2 = plat% ramAddr + 0x1000 := rfl
  have ha : ((plat% ramAddr + 0x1000 : Word) - BitVec.ofNat 64 16 + BitVec.ofNat 64 j).toNat =
      plat% ramAddr + 0xff0 + j := by
    simp [BitVec.toNat_add]; omega
  have hro : zesuImage.rodataByte? (plat% ramAddr + 0xff0 + j) = none := by
    cases hq : zesuImage.rodataByte? (plat% ramAddr + 0xff0 + j) with
    | none => rfl
    | some b => have := zesu_rodata_range hq; unfold Layout.rodataHi at this; omega
  rw [hr]
  simp only [witness]
  rw [ha, hro]
  simp; omega

end ZesuExec.Fn.F0
