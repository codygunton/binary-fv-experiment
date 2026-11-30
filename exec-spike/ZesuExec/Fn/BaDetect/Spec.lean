import ZesuExec.Fn.BaDetect.Runs
import ZesuExec.Fn.Memset.Spec
import ZesuExec.Fn.Preserve
import ZesuExec.Fn.MergeInPlace.Spill

/-!
# `transition.BaTracker.detectAndRecord__anon_2554` (`BAD`): draft contract

Draft, unreviewed (`STATEMENTS.md` S34, `map/reviews.json`); level `machine-only`: what the
function may write, that it returns, and that the allocator state stays valid. The values it
records are not specified.

`detectAndRecord(self = a0, bai = a1, ctx = a2, from_tx_id = a3)` (`transition.zig:145`): `σ` is
the allocator contract `A` the caller works against and the entry machine `m`. `fp` is the entry
`sp`; the frame is `[fp - 0x820, fp)`, and callees use up to `hmStk` bytes below it (`stackN`).

* `E σ`: the memory of `evm_state` the function reads (`ctx.journaled_state.inner.evm_state` at
  `ctx + 0x328`): its header, its block, and the block of every account's `storage` map
  (header at account `+ 0x98`).
* `Fp σ`: where the function may write: the stack, the tracker `self` (0x88 bytes), and the
  allocator's arena outside `E σ`.
* `TrackOkX σ L m exA exW`: the tracker maps the region touches, `committed` (`self + 0x10`) and
  `committed_storage` (`self + 0x20`) with each inner `SlotMapUnmanaged(u256)`: well formed, their
  blocks live in `L`, pairwise disjoint, and with the allocator's private memory apart from
  `E σ`. Inner slots in `exA` are not maps (a fresh `getOrPut` slot); those in `exW` have their
  counts stale (between `clearRetainingCapacity`'s `memset` and its count stores).

`Pre`: entry `pc`, rodata, stack, `self` readable and outside the stack and the arena, the
allocator object at `self` (`AllocObj`), `evm_state` and every account's storage map well formed,
the stack and `self` apart from `E σ`, and a live list `L` with `Heap L` and `TrackOk`.
`Post`: `Returns`, memory unchanged outside `Fp σ`, and some live list with `Heap`.

Obligations on the caller (`transitionWithContext`, `f_8001e8fc`), recorded in `reviews.json`:
`self.alloc` is `alt_fl_alloc`'s allocator; `evm_state` and the tracker's maps are well formed
and disjoint; `stackN` bytes of stack.
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Fn.HashMap
open ZesuExec.Fn.MergeInPlace (FrameU64)

/-- The allocator contract, the entry machine, and the four draft callee contracts this proof
assumes (programme plan rule 11): an end theorem over `σ` is `closed-on-assumptions`. -/
structure Sig where
  A : AllocContract zesuImage
  m : Machine
  hput : PutKASpec A
  hgcs : GopCSSpec A
  hgu : GopUSpec A
  hidx : IdxASpec

namespace Sig
variable (σ : Sig)
abbrev fp : Word := σ.m.reg 2
abbrev self : Word := σ.m.reg 10
abbrev ctx : Word := σ.m.reg 12
/-- `evm_state`'s header. -/
abbrev H : Word := σ.ctx + w 0x328
/-- The frame base: `sp` in the body. -/
abbrev fb : Word := σ.fp - w frameN
abbrev hK : Word := σ.self + w 0x10
abbrev hC : Word := σ.self + w 0x20
/-- `evm_state`'s metadata and capacity. -/
abbrev emd : Word := mdp σ.m σ.H
abbrev ecap : Nat := cap σ.m σ.H
/-- Account `j` and its storage map's header. -/
abbrev acct (j : Nat) : Word := valAt acctLay σ.m σ.H j
abbrev sh (j : Nat) : Word := σ.acct j + w 0x98
end Sig

def stackN : Nat := frameN + hmStk

def StackR (σ : Sig) (a : Word) : Prop := InRange (σ.fp - w stackN) stackN a

def E (σ : Sig) (a : Word) : Prop :=
  InRange σ.H 16 a ∨ InBlock acctLay σ.m σ.H a ∨
    (σ.emd ≠ 0 ∧ ∃ j < σ.ecap, Used σ.m σ.H j ∧ InBlock storLay σ.m (σ.sh j) a)

def Fp (σ : Sig) (a : Word) : Prop :=
  StackR σ a ∨ InRange σ.self 0x88 a ∨ (σ.A.Arena a ∧ ¬ E σ a)

/-- The inner map of `committed_storage` slot `i`. -/
abbrev inner (σ : Sig) (m : Machine) (i : Nat) : Word := valAt csLay m σ.hC i

/-- Slot `i` of `committed_storage` holds a map. -/
def Live (σ : Sig) (m : Machine) (exA : Nat → Prop) (i : Nat) : Prop :=
  mdp m σ.hC ≠ 0 ∧ i < cap m σ.hC ∧ Used m σ.hC i ∧ ¬ exA i
/-- An address in a block of the tracker maps. -/
def TBlk (σ : Sig) (m : Machine) (exA : Nat → Prop) (a : Word) : Prop :=
  InBlock knownLay m σ.hK a ∨ InBlock csLay m σ.hC a ∨
    ∃ i, Live σ m exA i ∧ InBlock slotLay m (inner σ m i) a

def TrackOkX (σ : Sig) (L : List (Word × Nat)) (m : Machine) (exA exW : Nat → Prop) : Prop :=
  Wf knownLay m σ.hK ∧ (mdp m σ.hK ≠ 0 → block knownLay m σ.hK ∈ L) ∧
  Wf csLay m σ.hC ∧ (mdp m σ.hC ≠ 0 → block csLay m σ.hC ∈ L) ∧
  (∀ i, Live σ m exA i → WfB slotLay m (inner σ m i) ∧ (¬ exW i → Counts m (inner σ m i)) ∧
      (mdp m (inner σ m i) ≠ 0 → block slotLay m (inner σ m i) ∈ L)) ∧
  (∀ a, InBlock knownLay m σ.hK a → ¬ InBlock csLay m σ.hC a) ∧
  (∀ i, Live σ m exA i → ∀ a, InBlock slotLay m (inner σ m i) a →
      ¬ InBlock knownLay m σ.hK a ∧ ¬ InBlock csLay m σ.hC a) ∧
  (∀ i j, Live σ m exA i → Live σ m exA j → i ≠ j → ∀ a,
      InBlock slotLay m (inner σ m i) a → ¬ InBlock slotLay m (inner σ m j) a) ∧
  (∀ a, σ.A.Priv L a ∨ TBlk σ m exA a → ¬ E σ a)

abbrev TrackOk (σ : Sig) (L : List (Word × Nat)) (m : Machine) : Prop :=
  TrackOkX σ L m (fun _ => False) (fun _ => False)

def Pre (σ : Sig) : Prop :=
  σ.m.pc.toNat = entry ∧ RodataLoaded zesuImage σ.m ∧ StackOk σ.m stackN ∧ RetAligned σ.m ∧
  RamRange σ.self 0x88 ∧ Present σ.m σ.self 0x88 ∧ σ.self.toNat % 8 = 0 ∧ AllocObj σ.m σ.self ∧
  (∀ a, InRange σ.self 0x88 a → ¬ StackR σ a ∧ ¬ σ.A.Arena a ∧ ¬ E σ a) ∧
  (∀ a, StackR σ a → ¬ σ.A.Arena a ∧ ¬ E σ a) ∧
  Wf acctLay σ.m σ.H ∧
  (σ.emd ≠ 0 → ∀ j < σ.ecap, Used σ.m σ.H j → Wf storLay σ.m (σ.sh j)) ∧
  ∃ L, σ.A.Heap L σ.m ∧ TrackOk σ L σ.m

def Post (σ : Sig) (m' : Machine) : Prop :=
  Returns σ.m m' ∧ SameOutside (Fp σ) σ.m m' ∧ ∃ L, σ.A.Heap L m'

/-! ## What every cut of the region keeps -/

/-- `ra, s0, s1, s2, …, s11`, saved at `fb + 0x818 - 8 q`. -/
def savedReg : List (Fin 32) := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Saved (σ : Sig) (m : Machine) : Prop :=
  ∀ q < 13, FrameU64 m σ.fb (0x818 - 8 * q) (σ.m.reg (savedReg.getD q 0))

/-- The frame words the region reads: `&committed`, `&committed_storage`, `ctx`, and the
allocator object `{ctx, vtable}` copied from `self`. -/
def Slots (σ : Sig) (m : Machine) : Prop :=
  FrameU64 m σ.fb 0x138 σ.hK ∧ FrameU64 m σ.fb 0x128 σ.hC ∧ FrameU64 m σ.fb 0x140 σ.ctx ∧
  FrameU64 m σ.fb 0x148 (rd σ.m σ.self 0 8) ∧ FrameU64 m σ.fb 0x150 (w TX.vtable)

def Core (σ : Sig) (m : Machine) : Prop :=
  Pre σ ∧ RodataLoaded zesuImage m ∧ Preserved σ.m m ∧ SameOutside (Fp σ) σ.m m ∧
  m.reg 2 = σ.fb ∧ m.reg 8 = σ.fp ∧ m.reg 19 = σ.self ∧ m.reg 21 = σ.fp - w 0x128 ∧
  Saved σ m ∧ Slots σ m

/-- Some live list with `Heap` and the tracker maps in order (exceptions `exA`, `exW`). -/
def Heaped (σ : Sig) (m : Machine) (exA exW : Nat → Prop) : Prop :=
  ∃ L, σ.A.Heap L m ∧ TrackOkX σ L m exA exW

/-! ## Budgets -/

/-- One storage slot: `getOrPut`, `getOrPutContext`, 200 instructions. -/
def PS : Nat := 2 * hmBound + 200
/-- What is left of the storage loop with next index `k` (at most `2^31` slots). -/
def Ri (k : Nat) : Nat := (2 ^ 31 - k) * PS + 200
/-- One account: the storage loop, `put`, `getIndex`, `memset`, 400 instructions. -/
def PA : Nat := 2 ^ 31 * PS + 4 * hmBound + 400

end ZesuExec.Fn.BaDetect
