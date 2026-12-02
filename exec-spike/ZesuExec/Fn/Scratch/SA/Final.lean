import ZesuExec.Fn.Scratch.SA.Proof
import ZesuExec.Fn.Alloc.Final
import ZesuExec.Image.All
import ZesuExec.Fn.Common
import ZesuExec.Sail.Run

/-!
# `scratch_arena.alloc` at the global image: `SA.sa_spec`, `SA.sa_sail`, `sa_spec_of`

`AllocPreS`, `SlowOut` and `AllocPostS`, the contract at `zesuImage` under its names and
statements since S13 (the text of `AllocPreSAt`, `SlowOutAt` and `AllocPostSAt` at `zesuImage`),
and the end theorems: `sa_spec_of` (generic in the child allocator) and `SA.sa_spec` (over the
proved allocator `Alloc.contract`) from `SA.sa_spec_of` at `zesuImage` (`SA.image_sub`,
`Image/All.lean`; `Image.RoRange zesuImage` from `Fn/Common`); `sail_reaches` lifts `SA.sa_spec`
to the Sail model. `SA.pre_nonvacuous` and `SA.post_snapshot` are in
`Fn/Scratch/AllocNonVacuous.lean`.

The register literals (`10 : Fin 32`) of the three definitions take `NeZero 32` from
`lastSize._proof_1`, the proof `Spec.lean` abstracted first, as the old `AllocSpec.lean` did, so
their elaborated values (and the `pre`/`post` hashes) are the old ones (D-S38.5-SA-f).
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec

attribute [local instance high] lastSize._proof_1 in
def AllocPreS (A : AllocContract zesuImage) (L : List (Word × Nat)) (m : Machine) : Prop :=
  RodataLoaded zesuImage m ∧ RetAligned m ∧ StackOk m 80 ∧
  RamRange (m.reg 10) 32 ∧ Present m (m.reg 10) 32 ∧
  m.load (m.reg 10 + 8) 8 = some (BitVec.ofNat 64 allocVt) ∧
  (m.reg 12).toNat < 64 ∧ needN m ≤ 2 ^ 62 ∧ (lastSize m).toNat < 2 ^ 62 ∧
  Fn.Disjoint (m.reg 10, 32) (m.reg 2 - 80, 80) ∧ A.Heap L m ∧
  (∀ a, InRange (m.reg 10) 32 a ∨ InRange (m.reg 2 - 80) 80 a → ¬ A.Priv L a) ∧
  (chunks m ≠ 0 → RamRange (chunks m) 24 ∧ Present m (chunks m + 8) 16 ∧ used m ≤ cap m ∧
    (chunks m).toNat + (cap m).toNat ≤ Layout.ramHi ∧
    Fn.Disjoint (chunks m + 8, 16) (m.reg 10, 32) ∧
    Fn.Disjoint (chunks m + 8, 16) (m.reg 2 - 80, 80) ∧
    ∀ a, InRange (chunks m + 8) 16 a → ¬ A.Priv L a)

attribute [local instance high] lastSize._proof_1 in
/-- After a new chunk was requested. -/
def SlowOut (A : AllocContract zesuImage) (L : List (Word × Nat)) (m m' : Machine) : Prop :=
  (m'.reg 10 = 0 ∧ A.Heap L m') ∨
  ∃ b : Word, b ≠ 0 ∧ A.Heap (L ++ [(b, newSize m)]) m' ∧ RamRange b (newSize m) ∧
    (∀ a, InRange b (newSize m) a → A.Priv L a) ∧
    word m' (m.reg 10 + 16) = b ∧ word m' (m.reg 10 + 24) = BitVec.ofNat 64 (newSize m) ∧
    word m' b = chunks m ∧ word m' (b + 8) = BitVec.ofNat 64 (newSize m) ∧
    m'.reg 10 = alignUp (b + 24) (m.reg 12) ∧ word m' (b + 16) = m'.reg 10 + m.reg 11 - b

attribute [local instance high] lastSize._proof_1 in
def AllocPostS (A : AllocContract zesuImage) (L : List (Word × Nat)) (m m' : Machine) : Prop :=
  Returns m m' ∧
  (Fits m → m'.reg 10 = alignUp (chunks m + used m) (m.reg 12) ∧
    word m' (chunks m + 16) = m'.reg 10 + m.reg 11 - chunks m ∧
    SameOutside (fun a => InRange (chunks m + 16) 8 a ∨ InRange (m.reg 2 - 64) 64 a) m m' ∧
    A.Heap L m') ∧
  (¬ Fits m →
    SameOutside (fun a => A.Priv L a ∨ InRange (m.reg 2 - 80) 80 a ∨
      InRange (m.reg 10 + 16) 16 a) m m' ∧ SlowOut A L m m')

/-- `scratch_arena.alloc` meets its contract for any child allocator meeting `AllocContract`. -/
theorem sa_spec_of (A : AllocContract zesuImage) (L : List (Word × Nat)) :
    Spec zesuImage allocEntryS 133 (AllocPreS A L) (AllocPostS A L) :=
  SA.sa_spec_of zesuImage SA.image_sub A L

/-- `scratch_arena.alloc` over the proved `alt_fl_alloc` (`Alloc.contract`). -/
theorem SA.sa_spec (L : List (Word × Nat)) :
    Spec zesuImage allocEntryS 133 (AllocPreS Alloc.contract L) (AllocPostS Alloc.contract L) :=
  ZesuExec.Fn.Scratch.sa_spec_of Alloc.contract L

theorem SA.sa_sail {L : List (Word × Nat)} {m : Machine} {s : BinaryFv.RiscV.State}
    (h : SailLink.Rel zesuImage m s) (hpc : m.pc.toNat = allocEntryS)
    (hpre : AllocPreS Alloc.contract L m) :
    SailLink.SailReaches zesuImage 133
      (fun s' => ∃ m', SailLink.Rel zesuImage m' s' ∧ AllocPostS Alloc.contract L m m') s :=
  SailLink.sail_reaches h (SA.sa_spec L m hpc hpre)

end ZesuExec.Fn.Scratch
