import ZesuExec.Fn.F3.Proof
import ZesuExec.Fn.F2.Final
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# F3 at the global image (programme plan S38.5)

`Pre` and `f3_spec`, the end theorem at `zesuImage` under its name and statement since S31 (`Pre`
is the text of `PreAt` at `zesuImage`): `f3_spec_of` at `zesuImage` (`image_sub`,
`Image/All.lean`) with decodeItem's contract `F2.f2_spec_of` there. The non-vacuity witness of
`Pre`.
-/

namespace ZesuExec.Fn.F3
open ZesuExec

attribute [local instance high] Pre._proof_1

/-- `nextUint64BoundaryDomain` plus the owned resources of `nextUint64BoundaryEntry`. -/
def Pre (m : Machine) : Prop :=
  let res := m.reg 10; let sl := m.reg 11; let st := m.reg 2 - 112
  let inp := wordAt m sl; let len := (wordAt m (sl + 8)).toNat
  RodataLoaded zesuImage m ∧ StackOk m 112 ∧ RetAligned m ∧
  -- result: 16 bytes in RAM, 8-aligned
  Machine.writable res.toNat 16 = true ∧ res.toNat % 8 = 0 ∧
  (∀ j < 16, (m.mem (res + BitVec.ofNat 64 j)).isSome) ∧
  -- slice: 16 bytes in RAM, 8-aligned
  Machine.writable sl.toNat 16 = true ∧ sl.toNat % 8 = 0 ∧
  (∀ j < 16, (m.mem (sl + BitVec.ofNat 64 j)).isSome) ∧
  -- input: `inputPointer ↦ₘ∗ input`, in a readable interval
  Machine.readable inp.toNat len = true ∧ (∀ j < len, (m.mem (inp + BitVec.ofNat 64 j)).isSome) ∧
  -- `separateRanges`; the stack is the 96-byte frame and the callee's 16 bytes
  Disjoint (inp, len) (res, 16) ∧ Disjoint (inp, len) (sl, 16) ∧ Disjoint (inp, len) (st, 112) ∧
  Disjoint (res, 16) (sl, 16) ∧ Disjoint (res, 16) (st, 112) ∧ Disjoint (sl, 16) (st, 112)

theorem f3_spec : Spec zesuImage entry bound Pre Post :=
  f3_spec_of zesuImage image_sub (F2.f2_spec_of zesuImage F2.image_sub)

/-! ## Non-vacuity -/

/-- Present bytes of the witness outside rodata and the slice: the 112 stack bytes below
`ramAddr+0x1000`, the result at `ramAddr+0x2000`, one input byte at `ramAddr+0x3000`. -/
def witnessRam (n : Nat) : Bool :=
  (plat% ramAddr + 0xf90 ≤ n && n < plat% ramAddr + 0x1000) || (plat% ramAddr + 0x2000 ≤ n && n < plat% ramAddr + 0x2010) || n == plat% ramAddr + 0x3000

/-- `a0 = ramAddr+0x2000` (result), `a1 = ramAddr+0x2010` (slice `{ramAddr+0x3000, 1}`), input `[0x00]`,
`sp = ramAddr+0x1000`, `ra = romAddr+0x0`, rodata loaded. -/
def witness : Machine where
  regs := fun i =>
    if i.val = 2 then plat% ramAddr + 0x1000 else if i.val = 1 then plat% romAddr
    else if i.val = 10 then plat% ramAddr + 0x2000 else if i.val = 11 then plat% ramAddr + 0x2010 else 0
  pc := BitVec.ofNat 64 entry
  mem := fun a =>
    match zesuImage.rodataByte? a.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none =>
      if witnessRam a.toNat then some 0
      else if plat% ramAddr + 0x2010 ≤ a.toNat ∧ a.toNat < plat% ramAddr + 0x2018 then
        some (Sym.byteOf plat% ramAddr + 0x3000 (a.toNat - plat% ramAddr + 0x2010))
      else if plat% ramAddr + 0x2018 ≤ a.toNat ∧ a.toNat < plat% ramAddr + 0x2020 then
        some (Sym.byteOf 1 (a.toNat - plat% ramAddr + 0x2018))
      else none

theorem witness_rodata : RodataLoaded zesuImage witness := by
  intro a b h
  have ha : a < 2 ^ 64 := by
    have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
  simp [witness, Nat.mod_eq_of_lt ha, h]

/-- Contract rule (a): `witness` satisfies `Pre`. -/
theorem pre_nonvacuous : ∃ m, Pre m := by
  refine ⟨witness, ?_⟩
  unfold Pre
  refine ⟨witness_rodata, ?_⟩
  repeat' apply And.intro
  all_goals first
    | decide +kernel
    | exact Or.inl (by decide +kernel)
    | exact Or.inr (by decide +kernel)
    | (unfold StackOk; decide +kernel)
    | (unfold RetAligned; decide +kernel)

end ZesuExec.Fn.F3
