import ZesuExec.Fn.F6.Proof
import ZesuExec.Fn.F3.Final
import ZesuExec.Fn.F2.Final
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# F6 at the global image (programme plan S38.5)

`Pre` and `f6_spec`, the end theorem at `zesuImage` under its name and statement since S31 (`Pre`
is the text of `PreAt` at `zesuImage`): `f6_spec_of` at `zesuImage` (`image_sub`,
`Image/All.lean`) with decodeItem's and nextUint64's contracts there (`F2.f2_spec_of`,
`F3.f3_spec_of`). The non-vacuity witness of `Pre`.
-/

namespace ZesuExec.Fn.F6
open ZesuExec

attribute [local instance high] Pre._proof_1

/-- `parentHeaderArgsWellFormed` and the owned resources of `parentHeaderEntryResources`. -/
def Pre (m : Machine) : Prop :=
  let res := m.reg 10; let inp := m.reg 11; let len := (m.reg 12).toNat; let sp := m.reg 2
  RodataLoaded zesuImage m ∧ StackOk m 512 ∧ RetAligned m ∧
  -- input: in the ZisK input buffer, `inputPointer ↦ₘ∗ input`
  Layout.inputLo ≤ inp.toNat ∧ inp.toNat + len ≤ Layout.inputHi ∧
  (∀ j < len, (m.mem (inp + BitVec.ofNat 64 j)).isSome) ∧
  -- result: 80 bytes in RAM, 8-aligned
  Machine.writable res.toNat 80 = true ∧ res.toNat % 8 = 0 ∧
  (∀ j < 80, (m.mem (res + BitVec.ofNat 64 j)).isSome) ∧
  -- the memcpy scratch word
  (∀ j < 8, (m.mem (BitVec.ofNat 64 Layout.extraParams + BitVec.ofNat 64 j)).isSome) ∧
  -- `separateRanges`: result, frame and callee area, scratch
  Disjoint (res, 80) (sp - 512, 512) ∧ Disjoint (BitVec.ofNat 64 Layout.extraParams, 8) (res, 80) ∧
  Disjoint (BitVec.ofNat 64 Layout.extraParams, 8) (sp - 512, 512) ∧
  -- `headerFits` of the outer header
  ∀ input, BytesAt m inp input → input.length = len → headerFits input

theorem f6_spec : Spec zesuImage entry 2178 Pre Post :=
  f6_spec_of zesuImage image_sub (F2.f2_spec_of zesuImage F2.image_sub)
    (F3.f3_spec_of zesuImage F3.image_sub (F2.f2_spec_of zesuImage F2.image_sub))

/-! ## Non-vacuity -/

/-- Present bytes of the witness outside rodata: the 512 stack bytes below `ramAddr+0x1800`, the
result at `ramAddr+0x2000`, the scratch word. -/
def witnessRam (n : Nat) : Bool :=
  (plat% ramAddr + 0x1600 ≤ n && n < plat% ramAddr + 0x1800) || (plat% ramAddr + 0x2000 ≤ n && n < plat% ramAddr + 0x2050) ||
    (Layout.extraParams ≤ n && n < Layout.extraParams + 8)

/-- The witness's memory: rodata from the image, `witnessRam` bytes zero. Irreducible so that
deciding register facts about `witness` never evaluates the image (plan rule 26). -/
@[irreducible] def witnessMem (a : BitVec 64) : Option (BitVec 8) :=
  match zesuImage.rodataByte? a.toNat with
  | some b => some (BitVec.ofNat 8 b)
  | none => if witnessRam a.toNat then some 0 else none

/-- `a0 = ramAddr+0x2000` (result), `a1 = 0x40000000`, `a2 = 0` (empty input), `sp = ramAddr+0x1800`,
`ra = romAddr+0x0`, rodata loaded. -/
def witness : Machine where
  regs := fun i =>
    if i.val = 2 then plat% ramAddr + 0x1800 else if i.val = 1 then plat% romAddr
    else if i.val = 10 then plat% ramAddr + 0x2000 else if i.val = 11 then 0x40000000 else 0
  pc := BitVec.ofNat 64 entry
  mem := witnessMem

theorem witness_rodata : RodataLoaded zesuImage witness := by
  intro a b h
  have ha : a < 2 ^ 64 := by
    have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
  simp [witness, witnessMem, Nat.mod_eq_of_lt ha, h]

/-- Above the rodata range the witness's memory is `witnessRam`; no image lookup (rule 26). -/
theorem witnessMem_ram (a : BitVec 64) (h : Layout.rodataHi ≤ a.toNat) :
    witnessMem a = if witnessRam a.toNat then some 0 else none := by
  unfold witnessMem
  cases hr : zesuImage.rodataByte? a.toNat with
  | none => rfl
  | some b => have := zesu_rodata_range hr; omega

theorem witness_present (base : Word) (n : Nat)
    (hb : ∀ j < n, Layout.rodataHi ≤ (base + BitVec.ofNat 64 j).toNat ∧
      witnessRam (base + BitVec.ofNat 64 j).toNat = true) :
    ∀ j < n, (witness.mem (base + BitVec.ofNat 64 j)).isSome := by
  intro j hj
  obtain ⟨h1, h2⟩ := hb j hj
  show (witnessMem _).isSome
  rw [witnessMem_ram _ h1, h2]; rfl

theorem witness_stack : StackOk witness 512 := by
  unfold StackOk
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    witness_present _ _ (by decide +kernel)⟩

theorem witness_regs : RetAligned witness ∧
    Layout.inputLo ≤ (witness.reg 11).toNat ∧
    (witness.reg 11).toNat + (witness.reg 12).toNat ≤ Layout.inputHi ∧
    Machine.writable (witness.reg 10).toNat 80 = true ∧ (witness.reg 10).toNat % 8 = 0 := by
  unfold RetAligned; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem witness_disjoint :
    Disjoint (witness.reg 10, 80) (witness.reg 2 - 512, 512) ∧
    Disjoint (BitVec.ofNat 64 Layout.extraParams, 8) (witness.reg 10, 80) ∧
    Disjoint (BitVec.ofNat 64 Layout.extraParams, 8) (witness.reg 2 - 512, 512) := by
  unfold Disjoint; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Contract rule (a): `witness` satisfies `Pre`. -/
theorem pre_nonvacuous : ∃ m, Pre m := by
  refine ⟨witness, ?_⟩
  have hr := witness_regs
  have hd := witness_disjoint
  have h12 : (witness.reg 12).toNat = 0 := by decide +kernel
  unfold Pre
  refine ⟨witness_rodata, witness_stack, hr.1, hr.2.1, hr.2.2.1, ?_, hr.2.2.2.1, hr.2.2.2.2,
    witness_present _ _ (by decide +kernel), witness_present _ _ (by decide +kernel),
    hd.1, hd.2.1, hd.2.2, ?_⟩
  · intro j hj; omega
  · intro input _ h2
    cases input with
    | nil => trivial
    | cons a l => simp only [List.length_cons] at h2; omega

end ZesuExec.Fn.F6
