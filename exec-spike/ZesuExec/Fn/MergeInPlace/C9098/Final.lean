import ZesuExec.Fn.MergeInPlace.C9098.Proof
import ZesuExec.Fn.AeLessThan.Final
import ZesuExec.Fn.Common
import ZesuExec.Image.All
import ZesuExec.Sail.Run
import ZesuExec.Platform

/-!
# `sort.block.mergeInPlace__anon_9098` at the global image: `m9098_spec` and `m9098_sail`

The end theorems under their names and statements since S16: `m9098_spec_of` at `zesuImage`
(`image_sub`, `Image/All.lean`), with the comparator's contract there (`AeLessThan.ae_spec_of`)
and `RoRange zesuImage` (`Fn/Common`); `sail_reaches` lifts it to the Sail model. The
postcondition is written out (it is `Post cfg` of `Fam.lean`): a return, memory changed only in
the output range and the stack of the copy and its comparator, and the output range a sorted
permutation of the two runs of 24-byte elements by their address fields (`MergeOf`, the model).
-/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.SailLink ZesuExec.Machine

section
variable (c : Cfg)

/- The `NeZero 32` argument of the literals `11`, `12 : Fin 32` is `Fam.lean`'s auxiliary proof
`low._proof_1`, as before S38.5, so that `Pre` is the same term and its statement hash is
unchanged (an auxiliary proof is shared only within its module). -/
attribute [local instance high] ZesuExec.Fn.MergeInPlace.C9098.low._proof_1 in
def Pre (m : Machine) : Prop :=
  RodataLoaded zesuImage m ∧ StackOk m (stk c) ∧ RetAligned m ∧
  Machine.readable (m.reg 11).toNat 16 = true ∧ (∀ j < 16, (m.mem (m.reg 11 + BitVec.ofNat 64 j)).isSome) ∧
  Machine.readable (m.reg 12).toNat 16 = true ∧ (∀ j < 16, (m.mem (m.reg 12 + BitVec.ofNat 64 j)).isSome) ∧
  aS m ≤ aE m ∧ aE m = bS m ∧ bS m ≤ bE m ∧
  Machine.writable (ptr m).toNat (24 * bE m) = true ∧
  (∀ j < 24 * bE m, (m.mem (ptr m + BitVec.ofNat 64 j)).isSome) ∧
  Disjoint (ptr m, 24 * bE m) (low c m, stk c) ∧
  Disjoint (m.reg 11, 16) (m.reg 12, 16) ∧ Disjoint (m.reg 11, 16) (frame c m, c.fs) ∧
  Disjoint (m.reg 12, 16) (frame c m, c.fs) ∧
  Sorted (c.key m) (win (items m (ptr m)) (aS m) (aE m)) ∧
  Sorted (c.key m) (win (items m (ptr m)) (bS m) (bE m)) ∧ c.pre m

end

theorem pre_iff {c : Cfg} {m : Machine} : Pre c m ↔ PreAt c zesuImage m := Iff.rfl

theorem m9098_spec : Spec zesuImage entry bound (Pre cfg)
    (fun m m' => Returns m m' ∧ SameOutside (Writes cfg m) m m' ∧
      MergeOf (cfg.key m) (win (items m (ptr m)) (aS m) (aE m))
        (win (items m (ptr m)) (bS m) (bE m)) (win (items m' (ptr m)) (aS m) (bE m))) :=
  m9098_spec_of zesuImage image_sub (AeLessThan.ae_spec_of zesuImage AeLessThan.image_sub)

theorem m9098_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre cfg m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧
      (Returns m m' ∧ SameOutside (Writes cfg m) m m' ∧
        MergeOf (cfg.key m) (win (items m (ptr m)) (aS m) (aE m))
          (win (items m (ptr m)) (bS m) (bE m)) (win (items m' (ptr m)) (aS m) (bE m)))) s :=
  sail_reaches h (m9098_spec m hpc hpre)

/-! ## Non-vacuity: a machine satisfying `Pre` -/

/-- The witness RAM's bytes: `A = {0, 1}` at `ramAddr+0x3000`, `B = {1, 2}` at `ramAddr+0x3010`, zero
elsewhere (the two 24-byte items at `ramAddr+0x2000` are zero). -/
def wByte (n : Nat) : Byte :=
  if n = plat% ramAddr + 0x3008 ∨ n = plat% ramAddr + 0x3010 then 1 else if n = plat% ramAddr + 0x3018 then 2 else 0

/-- `sp = ramAddr+0x1000`, `ra = romAddr+0x0`, `a0 = ramAddr+0x2000`, `a1 = ramAddr+0x3000`,
`a2 = ramAddr+0x3010`; the image's rodata and the witness RAM present, nothing else. -/
def witness : Machine where
  regs := fun i =>
    if i.val = 2 then w plat% ramAddr + 0x1000 else if i.val = 1 then w plat% romAddr
    else if i.val = 10 then w plat% ramAddr + 0x2000 else if i.val = 11 then w plat% ramAddr + 0x3000
    else if i.val = 12 then w plat% ramAddr + 0x3010 else 0
  pc := w entry
  mem := fun x =>
    match zesuImage.rodataByte? x.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => if Rotate.witnessRam x.toNat then some (wByte x.toNat) else none

theorem witness_ram {x : Word} (h : Rotate.witnessRam x.toNat = true) :
    witness.mem x = some (wByte x.toNat) := by
  have hlo : plat% ramAddr ≤ x.toNat := by simp [Rotate.witnessRam] at h; omega
  have hro : zesuImage.rodataByte? x.toNat = none := by
    cases h' : zesuImage.rodataByte? x.toNat with
    | none => rfl
    | some b => have := zesu_rodata_range h'; unfold Layout.rodataHi at this; omega
  simp only [witness, hro, h, if_true]

theorem witness_at {base j : Nat} (h1 : plat% ramAddr ≤ base) (h2 : base + j < plat% ramAddr + 0x10000) :
    witness.mem (w base + w j) = some (wByte (base + j)) := by
  have e : (w base + w j).toNat = base + j := by
    rw [toNat_add_ofNat (by simp; omega)]; simp; omega
  rw [witness_ram (by rw [e]; simp [Rotate.witnessRam]; omega), e]

theorem witness_u64 {base : Nat} (off : Nat) (h1 : plat% ramAddr ≤ base) (h2 : base + 16 < plat% ramAddr + 0x10000)
    (hoff : off + 8 ≤ 16) :
    u64 witness (w base) off = (ofBytesLE (byteList (fun j => wByte (base + j)) off 8)).toNat := by
  unfold u64; congr 2
  exact byteList_congr fun t ht => by rw [witness_at h1 (by omega)]; rfl

theorem wit_aS : aS witness = 0 := by
  unfold aS; rw [show witness.reg 11 = w plat% ramAddr + 0x3000 from rfl, witness_u64 0 (by omega) (by omega)
    (by omega)]; decide
theorem wit_aE : aE witness = 1 := by
  unfold aE; rw [show witness.reg 11 = w plat% ramAddr + 0x3000 from rfl, witness_u64 8 (by omega) (by omega)
    (by omega)]; decide
theorem wit_bS : bS witness = 1 := by
  unfold bS; rw [show witness.reg 12 = w plat% ramAddr + 0x3010 from rfl, witness_u64 0 (by omega) (by omega)
    (by omega)]; decide
theorem wit_bE : bE witness = 2 := by
  unfold bE; rw [show witness.reg 12 = w plat% ramAddr + 0x3010 from rfl, witness_u64 8 (by omega) (by omega)
    (by omega)]; decide

theorem sorted_one {G : Nat → Nat → Byte} {lo : Nat} (key : List Byte → List Byte) :
    Sorted key (win G lo (lo + 1)) := by
  rw [win_one]; exact List.pairwise_singleton _ _

/-- Contract rule (a): `Pre` holds of a concrete machine (`A = [0, 1)`, `B = [1, 2)`, two equal
elements; `StackOk` for the copy's 0xf0-byte frame and the comparator's 208 bytes below it). -/
theorem pre_nonvacuous : ∃ m, Pre cfg m := by
  refine ⟨witness, ?_⟩
  have r1 : witness.reg 1 = w plat% romAddr := rfl
  have r2 : witness.reg 2 = w plat% ramAddr + 0x1000 := rfl
  have r10 : witness.reg 10 = w plat% ramAddr + 0x2000 := rfl
  have r11 : witness.reg 11 = w plat% ramAddr + 0x3000 := rfl
  have r12 : witness.reg 12 = w plat% ramAddr + 0x3010 := rfl
  have hfr : (frame cfg witness).toNat = plat% ramAddr + 0xf10 := by
    unfold frame; rw [r2]; decide
  have hlow : (low cfg witness).toNat = plat% ramAddr + 0xe40 := by
    unfold low; rw [r2]; decide
  have hsome : ∀ base j, plat% ramAddr ≤ base → base + j < plat% ramAddr + 0x10000 →
      (witness.mem (w base + w j)).isSome := fun base j h1 h2 => by rw [witness_at h1 h2]; rfl
  refine ⟨fun x b h => ?_, ⟨by rw [r2]; decide, by rw [r2]; decide, by rw [r2]; decide,
    fun j hj => ?_⟩, by unfold RetAligned; rw [r1]; decide, by rw [r11]; decide,
    fun j hj => by rw [r11]; exact hsome _ _ (by omega) (by omega), by rw [r12]; decide,
    fun j hj => by rw [r12]; exact hsome _ _ (by omega) (by omega),
    by rw [wit_aS, wit_aE]; decide, by rw [wit_aE, wit_bS], by rw [wit_bS, wit_bE]; decide,
    ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · have hx : x < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [witness, Nat.mod_eq_of_lt hx, h]
  · rw [r2]
    have : w plat% ramAddr + 0x1000 - BitVec.ofNat 64 (stk cfg) = w plat% ramAddr + 0xe40 := by decide
    rw [this]; exact hsome _ _ (by omega) (by simp [stk, cs, cfg] at hj; omega)
  · rw [wit_bE]; simp only [ptr, r10]; decide
  · rw [wit_bE] at hj; simp only [ptr, r10]; exact hsome _ _ (by omega) (by omega)
  · unfold Disjoint; rw [wit_bE, hlow]; simp only [ptr, r10, stk, cs, cfg]; decide
  · unfold Disjoint; rw [r11, r12]; decide
  · unfold Disjoint; rw [r11, hfr]; simp only [cfg]; decide
  · unfold Disjoint; rw [r12, hfr]; simp only [cfg]; decide
  · rw [wit_aS, wit_aE]; exact sorted_one _
  · rw [wit_bS, wit_bE]; exact sorted_one _

end ZesuExec.Fn.MergeInPlace.C9098
