import ZesuExec.Fn.SszRoot.SparseProof
import ZesuExec.Fn.SszRoot.ProgProof
import ZesuExec.Fn.Sha256.Final
import ZesuExec.Image.All
import ZesuExec.Fn.Common
import ZesuExec.Sail.Run
import ZesuExec.Platform

/-!
# `sparseRoot` and `progressiveRootAt` at the global image (programme plan S38.5)

`PreN`, `SparsePre`, `ProgPre`, `ShaSpec`, `Sparse.SparseSpec`, `Prog.SparseSpec`,
`Prog.ProgSpec` with their old text at `zesuImage`; the end theorems under their names and
statements since S31: `sparseRoot_spec` (`sparse_spec_of` at `zesuImage`, `image_sub`,
`Image/All.lean`, with `Sha256.sha256_spec`), `progressiveRootAt_spec`, `prog_spec` (the plan's
theorem with both callee contracts as hypotheses), the Sail theorems, and a machine satisfying
each precondition.
-/

namespace ZesuExec.Fn.SszRoot
open ZesuExec ZesuExec.Machine ZesuExec.Fn

attribute [local instance high] outOf._proof_1 in
/-- The old text of `PreN` at `zesuImage`. The `NeZero 32` proof inside `m.reg` is the one
`Spec.lean`'s definitions share (`outOf._proof_1`), as in `PreN` before the conversion, so the
elaborated term, and the statement hashes over it, are unchanged. -/
def PreN (need : Nat) (m : Machine) : Prop :=
  RodataLoaded zesuImage m ∧ StackOk m need ∧ RetAligned m ∧
  srcOk m.mem (chunkPtr m).toNat (32 * lenOf m) = true ∧
  dstOk m.mem (outOf m).toNat 32 = true ∧ dstOk m.mem Sha256.bump 16 = true ∧
  dstOk m.mem Layout.extraParams 8 = true ∧
  [(m.reg 2 - BitVec.ofNat 64 need, need), outR m, Sha256.bumpR, Sha256.stageR, chunkR m].Pairwise
    Disjoint

def SparsePre (m : Machine) : Prop := depthOf m ≤ 26 ∧ PreN (sparseNeed m) m

def ProgPre (m : Machine) : Prop := progFits (lenOf m) (depthOf m) = true ∧ PreN (progNeed m) m

attribute [local instance high] outOf._proof_1 in
/-- The `zkvm_sha256` contract `prog_spec` assumes (`Sha256.sha256_spec 64`). -/
def ShaSpec : Prop :=
  Spec zesuImage Sha256.entry (Sha256.bound 64)
    (fun m => Sha256.Pre m ∧ (m.reg 11).toNat = 64) Sha256.Post

end ZesuExec.Fn.SszRoot

namespace ZesuExec.Fn.SszRoot.Sparse
open ZesuExec ZesuExec.Machine ZesuExec.Fn ZesuExec.SailLink

/-- The `sparseRoot` contract at depth `d` on `n` chunks, budget `sparseCost d n`. -/
def SparseSpec : Prop :=
  ∀ d n, Spec zesuImage sparseEntry (sparseCost d n)
    (fun m => SparsePre m ∧ depthOf m = d ∧ lenOf m = n) SparsePost

theorem sparseRoot_spec : SparseSpec :=
  sparse_spec_of zesuImage image_sub Sha256.sha256_spec

theorem sparseRoot_sail {m : Machine} {s : BinaryFv.RiscV.State}
    (h : Rel zesuImage m s) (hpc : m.pc.toNat = sparseEntry) (hpre : SparsePre m) :
    SailReaches zesuImage (sparseCost (depthOf m) (lenOf m))
      (fun s' => ∃ m', Rel zesuImage m' s' ∧ SparsePost m m') s :=
  sail_reaches h (sparseRoot_spec _ _ m hpc ⟨hpre, rfl, rfl⟩)

/-- The witness's own bytes: the stack `sparseStack 2` below `sp = ramAddr+0x10000`, the result at
`ramAddr+0x20000`, three chunks at `ramAddr+0x30000`, `zkvm_sha256`'s bump words and the staging word. -/
def nvByte (a : Nat) : Option Nat :=
  if plat% ramAddr + 0xfbc0 ≤ a ∧ a < plat% ramAddr + 0x10000 then some 0
  else if plat% ramAddr + 0x20000 ≤ a ∧ a < plat% ramAddr + 0x20020 then some 0
  else if plat% ramAddr + 0x30000 ≤ a ∧ a < plat% ramAddr + 0x30060 then some (a % 251)
  else if Sha256.bump ≤ a ∧ a < Sha256.bump + 16 then some 0
  else if Layout.extraParams ≤ a ∧ a < Layout.extraParams + 8 then some 0
  else none

/-- `sparseRoot(ramAddr+0x20000, ramAddr+0x30000, 3, 2)` with rodata loaded. -/
def nvMachine : Machine where
  regs := fun i => if i.val = 2 then plat% ramAddr + 0x10000 else if i.val = 1 then plat% romAddr
    else if i.val = 10 then plat% ramAddr + 0x20000 else if i.val = 11 then plat% ramAddr + 0x30000
    else if i.val = 12 then 3 else if i.val = 13 then 2 else 0
  pc := BitVec.ofNat 64 sparseEntry
  mem := fun a => match nvByte a.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => match zesuImage.rodataByte? a.toNat with
      | some b => some (BitVec.ofNat 8 b)
      | none => none

theorem nv_ro : RodataLoaded zesuImage nvMachine := by
  intro a b h
  have ha := rodata_lo a b h
  have hlo : Layout.ramLo = plat% ramAddr := rfl
  have hn : nvByte a = none := by
    unfold nvByte Sha256.bump Layout.extraParams
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  simp only [nvMachine, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), hn, h]

theorem pre_nonvacuous : ∃ m : Machine, m.pc.toNat = sparseEntry ∧ SparsePre m :=
  ⟨nvMachine, by decide +kernel, by decide +kernel, nv_ro, by unfold StackOk; decide +kernel,
    by unfold RetAligned; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by unfold Disjoint; decide +kernel⟩

end ZesuExec.Fn.SszRoot.Sparse

namespace ZesuExec.Fn.SszRoot.Prog
open ZesuExec ZesuExec.Machine ZesuExec.Fn ZesuExec.SailLink

/-- The `sparseRoot` contract (`Sparse.sparseRoot_spec`), per depth and length. -/
def SparseSpec : Prop :=
  ∀ d n, Spec zesuImage sparseEntry (sparseCost d n)
    (fun m => SparsePre m ∧ depthOf m = d ∧ lenOf m = n) SparsePost

/-- The `progressiveRootAt` contract, per depth and length. -/
def ProgSpec : Prop :=
  ∀ d n, Spec zesuImage progEntry (progCost n d)
    (fun m => ProgPre m ∧ depthOf m = d ∧ lenOf m = n) ProgPost

/-- `progressiveRootAt` against `ProgPre`/`ProgPost`, given the contracts of `zkvm_sha256` and
`sparseRoot`. -/
theorem prog_spec (hsha : ShaSpec) (hsp : SparseSpec) : ProgSpec :=
  prog_spec_at zesuImage image_sub hsha hsp

theorem progressiveRootAt_spec : ProgSpec :=
  prog_spec (Sha256.sha256_spec 64) Sparse.sparseRoot_spec

theorem progressiveRootAt_sail {m : Machine} {s : BinaryFv.RiscV.State}
    (h : Rel zesuImage m s) (hpc : m.pc.toNat = progEntry) (hpre : ProgPre m) :
    SailReaches zesuImage (progCost (lenOf m) (depthOf m))
      (fun s' => ∃ m', Rel zesuImage m' s' ∧ ProgPost m m') s :=
  sail_reaches h (progressiveRootAt_spec _ _ m hpc ⟨hpre, rfl, rfl⟩)

/-- The witness's own bytes: 4 KiB of stack below `sp = ramAddr+0x10000`, the result at
`ramAddr+0x20000`, three chunks at `ramAddr+0x30000`, `zkvm_sha256`'s bump words and the staging word. -/
def nvByte (a : Nat) : Option Nat :=
  if plat% ramAddr + 0xf000 ≤ a ∧ a < plat% ramAddr + 0x10000 then some 0
  else if plat% ramAddr + 0x20000 ≤ a ∧ a < plat% ramAddr + 0x20020 then some 0
  else if plat% ramAddr + 0x30000 ≤ a ∧ a < plat% ramAddr + 0x30060 then some (a % 251)
  else if Sha256.bump ≤ a ∧ a < Sha256.bump + 16 then some 0
  else if Layout.extraParams ≤ a ∧ a < Layout.extraParams + 8 then some 0
  else none

/-- `progressiveRootAt(ramAddr+0x20000, ramAddr+0x30000, 3, 0)` with rodata loaded. -/
def nvMachine : Machine where
  regs := fun i => if i.val = 2 then plat% ramAddr + 0x10000 else if i.val = 1 then plat% romAddr
    else if i.val = 10 then plat% ramAddr + 0x20000 else if i.val = 11 then plat% ramAddr + 0x30000
    else if i.val = 12 then 3 else 0
  pc := BitVec.ofNat 64 progEntry
  mem := fun a => match nvByte a.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => match zesuImage.rodataByte? a.toNat with
      | some b => some (BitVec.ofNat 8 b)
      | none => none

theorem nv_ro : RodataLoaded zesuImage nvMachine := by
  intro a b h
  have ha := rodata_lo a b h
  have hlo : Layout.ramLo = plat% ramAddr := rfl
  have hn : nvByte a = none := by
    unfold nvByte Sha256.bump Layout.extraParams
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  simp only [nvMachine, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), hn, h]

/-- The stack `progressiveRootAt` needs on 3 chunks at depth 0. -/
theorem nv_need : progNeed nvMachine = 0x580 := by
  have h3 : lenOf nvMachine = 3 := rfl
  have h0 : depthOf nvMachine = 0 := rfl
  unfold progNeed
  rw [h3, h0, progStack_ne (by decide), show 3 - 2 ^ 0 = 2 from rfl, progStack_ne (by decide),
    show 2 - 2 ^ 2 = 0 from rfl, progStack, if_pos rfl]
  rfl

theorem nv_fits : progFits (lenOf nvMachine) (depthOf nvMachine) = true := by
  have h3 : lenOf nvMachine = 3 := rfl
  have h0 : depthOf nvMachine = 0 := rfl
  rw [h3, h0, progFits, if_neg (by decide), if_pos (by decide), show 3 - 2 ^ 0 = 2 from rfl,
    progFits, if_neg (by decide), if_pos (by decide), show 2 - 2 ^ 2 = 0 from rfl, progFits,
    if_pos rfl]

theorem pre_nonvacuous : ∃ m : Machine, m.pc.toNat = progEntry ∧ ProgPre m :=
  ⟨nvMachine, by decide +kernel, nv_fits, by
    rw [PreN, nv_need]
    exact ⟨nv_ro, by unfold StackOk; decide +kernel, by unfold RetAligned; decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by unfold Disjoint; decide +kernel⟩⟩

end ZesuExec.Fn.SszRoot.Prog
