import ZesuExec.Fn.F2.Proof
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# F2 at the global image (programme plan S38.5)

`Pre` and `f2_spec`, the end theorem at `zesuImage` under its name and statement since S31 (`Pre`
is the text of `PreAt` at `zesuImage`): `f2_spec_of` at `zesuImage` (`image_sub`,
`Image/All.lean`). The non-vacuity witness of `Pre`.
-/

namespace ZesuExec.Fn.F2
open ZesuExec

attribute [local instance high] Pre._proof_1

/-- `decodeItemC1BDomain` plus the owned resources of `decodeItemEntryResources`. -/
def Pre (m : Machine) : Prop :=
  let out := m.reg 10; let inp := m.reg 11; let len := (m.reg 12).toNat
  let fr := m.reg 2 - 16
  RodataLoaded zesuImage m ∧ StackOk m 16 ∧ RetAligned m ∧
  -- input: `inputPointer ↦ₘ∗ input`, in a readable interval
  Machine.readable inp.toNat len = true ∧ (∀ j < len, (m.mem (inp + BitVec.ofNat 64 j)).isSome) ∧
  -- outcome: `outputPointer ↦ₘ∗ before`, 40 bytes in RAM, 8-aligned (aligned stores)
  Machine.writable out.toNat 40 = true ∧ out.toNat % 8 = 0 ∧
  (∀ j < 40, (m.mem (out + BitVec.ofNat 64 j)).isSome) ∧
  -- `separateRanges`
  Disjoint (inp, len) (out, 40) ∧ Disjoint (inp, len) (fr, 16) ∧ Disjoint (out, 40) (fr, 16)

theorem f2_spec : Spec zesuImage entry bound Pre Post := f2_spec_of zesuImage image_sub

/-! ## Non-vacuity -/

/-- Bytes a witness machine holds outside rodata: the frame below `sp = ramAddr+0x1000`, the
outcome struct at `ramAddr+0x2000`, one input byte at `ramAddr+0x3000`. -/
def witnessRam (n : Nat) : Bool :=
  (plat% ramAddr + 0xff0 ≤ n && n < plat% ramAddr + 0x1000) || (plat% ramAddr + 0x2000 ≤ n && n < plat% ramAddr + 0x2028) || n == plat% ramAddr + 0x3000

/-- `a0 = ramAddr+0x2000`, `a1 = ramAddr+0x3000`, `a2 = 1` (input `[0x00]`), `sp = ramAddr+0x1000`,
`ra = romAddr+0x0`, the image's rodata loaded, every other present byte zero. -/
def witness : Machine where
  regs := fun i =>
    if i.val = 2 then plat% ramAddr + 0x1000 else if i.val = 1 then plat% romAddr
    else if i.val = 10 then plat% ramAddr + 0x2000 else if i.val = 11 then plat% ramAddr + 0x3000
    else if i.val = 12 then 1 else 0
  pc := BitVec.ofNat 64 entry
  mem := fun a =>
    match zesuImage.rodataByte? a.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => if witnessRam a.toNat then some 0 else none

theorem witness_rodata : RodataLoaded zesuImage witness := by
  intro a b h
  have ha : a < 2 ^ 64 := by
    have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
  simp [witness, Nat.mod_eq_of_lt ha, h]

/-- Contract rule (a): `witness` satisfies `Pre`. -/
theorem pre_nonvacuous : ∃ m, Pre m := by
  refine ⟨witness, ?_⟩
  refine ⟨witness_rodata, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try unfold StackOk) <;> (try unfold RetAligned) <;> (try unfold Disjoint) <;> decide +kernel

end ZesuExec.Fn.F2
