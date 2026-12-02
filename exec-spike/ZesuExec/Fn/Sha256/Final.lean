import ZesuExec.Fn.Sha256.Proof
import ZesuExec.Image.All
import ZesuExec.Fn.Common
import ZesuExec.Platform

/-!
# `zkvm_sha256` at the global image (programme plan S38.5)

`Pre` and `sha256_spec`, the end theorem at `zesuImage` under its name and statement since S31:
`sha256_spec_of` at `zesuImage` (`image_sub`, `Image/All.lean`). A machine satisfying `Pre`.
-/

namespace ZesuExec.Fn.Sha256
open ZesuExec ZesuExec.Machine ZesuExec.Fn

attribute [local instance high] msgOf._proof_1 in
/-- The old text of `Pre` at `zesuImage`. The `NeZero 32` proof inside `m.reg 11` is the one
`Spec.lean`'s definitions share (`msgOf._proof_1`), as in `Pre` before the conversion, so the
elaborated term, and its statement hash, is unchanged. -/
def Pre (m : Machine) : Prop :=
  RodataLoaded zesuImage m ∧ StackOk m frameSize ∧ RetAligned m ∧
  ((m.reg 11).toNat = 0 ∨ srcOk m.mem (m.reg 10).toNat (m.reg 11).toNat = true) ∧
  dstOk m.mem (m.reg 12).toNat 32 = true ∧ dstOk m.mem bump 16 = true ∧
  dstOk m.mem Layout.extraParams 8 = true ∧
  [frameR m, outR m, bumpR, stageR].Pairwise Disjoint ∧
  ((m.reg 11).toNat = 0 ∨ (Disjoint (inR m) (frameR m) ∧ Disjoint (inR m) bumpR ∧
    Disjoint (inR m) stageR))

theorem sha256_spec (n : Nat) :
    Spec zesuImage entry (bound n) (fun m => Pre m ∧ (m.reg 11).toNat = n) Post :=
  sha256_spec_of zesuImage image_sub n

/-- The witness's own bytes: the frame below `sp = ramAddr+0x10000`, `out` at `ramAddr+0x20000`, three
input bytes at `ramAddr+0x30000`, the bump words and the staging word. -/
def nvByte (a : Nat) : Option Nat :=
  if plat% ramAddr + 0xff20 ≤ a ∧ a < plat% ramAddr + 0x10000 then some 0
  else if plat% ramAddr + 0x20000 ≤ a ∧ a < plat% ramAddr + 0x20020 then some 0
  else if plat% ramAddr + 0x30000 ≤ a ∧ a < plat% ramAddr + 0x30003 then some (0x61 + (a - plat% ramAddr + 0x30000))
  else if bump ≤ a ∧ a < bump + 16 then some 0
  else if Layout.extraParams ≤ a ∧ a < Layout.extraParams + 8 then some 0
  else none

/-- `zkvm_sha256("abc", 3, ramAddr+0x20000)` with rodata loaded. -/
def nvMachine : Machine where
  regs := fun i => if i.val = 2 then plat% ramAddr + 0x10000 else if i.val = 1 then plat% romAddr
    else if i.val = 10 then plat% ramAddr + 0x30000 else if i.val = 11 then 3
    else if i.val = 12 then plat% ramAddr + 0x20000 else 0
  pc := BitVec.ofNat 64 entry
  mem := fun a => match nvByte a.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => match zesuImage.rodataByte? a.toNat with
      | some b => some (BitVec.ofNat 8 b)
      | none => none

theorem nv_ro : RodataLoaded zesuImage nvMachine := by
  intro a b h
  have ha : a < Layout.ramLo := by
    have := (zesu_rodata_range h).2
    unfold Layout.rodataHi at this; unfold Layout.ramLo; omega
  have hlo : Layout.ramLo = plat% ramAddr := rfl
  have hn : nvByte a = none := by
    unfold nvByte bump Layout.extraParams
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  simp only [nvMachine, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), hn, h]

theorem pre_nonvacuous : ∃ m : Machine, m.pc.toNat = entry ∧ Pre m :=
  ⟨nvMachine, by decide +kernel, nv_ro, by unfold StackOk; decide +kernel,
    by unfold RetAligned; decide +kernel, Or.inr (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, by unfold Disjoint; decide +kernel,
    Or.inr (by unfold Disjoint; decide +kernel)⟩

end ZesuExec.Fn.Sha256
