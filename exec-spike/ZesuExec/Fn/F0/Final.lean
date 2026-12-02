import ZesuExec.Fn.F0.Proof
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# F0 at the global image (programme plan S38.4)

`Pre` and `f0_spec`, the end theorem at `zesuImage` under its name and statement since S31:
`f0_spec_of` at `zesuImage` (`image_sub`, `Image/All.lean`). The non-vacuity witness of `Pre`.
-/

namespace ZesuExec.Fn.F0
open ZesuExec ZesuExec.Fn

def Pre (m : Machine) : Prop := RodataLoaded zesuImage m ∧ StackOk m 16 ∧ RetAligned m

theorem f0_spec : Spec zesuImage entry bound Pre Post := f0_spec_of zesuImage image_sub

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

/-- Contract rule (a): `witness` satisfies `Pre`. -/
theorem pre_nonvacuous : ∃ m, Pre m := by
  refine ⟨witness, ?_⟩
  unfold Pre
  exact ⟨witness_rodata, by unfold StackOk; decide +kernel, by unfold RetAligned; decide +kernel⟩

end ZesuExec.Fn.F0
